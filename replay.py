#!/usr/bin/env python3
"""Replay shelf proofs using a cached checkout of the pinned upstream revision."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
FC = "cf95275ab9c511809aadb90ee53855a2c9054188"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
FLAGS = ("-j1", "-M8192", "-DwarningAsError=true")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GRAPH_MODULES = ("Domination", "Independence", "Induced")
GRAPH_DIR = Path("FormalConjecturesForMathlib/Combinatorics/SimpleGraph")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def command(*argv, cwd, env=None):
    return subprocess.check_output(argv, cwd=cwd, env=env, text=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def proof_probe(target, declarations, definitions):
    code = f"""import Solution
import Lean
open Lean Elab Command Meta

set_option pp.all true in
run_cmd do
  let .thmInfo info ← getConstInfo ``{target} | throwError "expected a theorem"
  let env ← getEnv
  unless env.getModuleIdxFor? info.name == env.getModuleIdx? `Solution do
    throwError "expected a theorem defined in Solution"
  liftTermElabM do
    IO.FS.writeFile "Solution.pp" ((← ppExpr info.type).pretty 100 ++ "\\n")
"""
    for index, name in enumerate(definitions):
        code += f"""    let .defnInfo di ← getConstInfo ``{name} | throwError "expected a definition"
    IO.FS.writeFile "definition-{index}.pp"
      ((← ppExpr di.type).pretty 100 ++ "\\n" ++ (← ppExpr di.value).pretty 100)
"""
    return code + "\n" + "".join(f"#print axioms {name}\n" for name in declarations)


def check_result(result, fc, env, graph_cache, scratch):
    pack = json.loads((result / "attestation.json").read_text())
    for subject in pack["subjects"]:
        relative = Path(subject["path"])
        if relative.parts[0] == "upstream":
            path = fc.joinpath(*relative.parts[1:])
        else:
            path = ROOT / relative
        require(digest(path) == subject["sha256"], f"Digest mismatch for {relative}")

    evidence = pack["verification_evidence"]
    target = evidence["target"]
    declarations = evidence["declaration_axioms"]
    definitions = evidence.get("definition_hashes", {})
    work = scratch / result.name
    work.mkdir()
    (work / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (work / "lakefile.toml").write_text('name = "replay"\n')
    shutil.copyfile(result / "Solution.lean", work / "Solution.lean")
    result_env = env | {"LEAN_PATH": os.pathsep.join((str(work), str(graph_cache), env["LEAN_PATH"]))}

    def lean(*args):
        return command("lake", "env", "lean", *FLAGS, *args, cwd=work, env=result_env)

    compiled = lean("-o", "Solution.olean", "Solution.lean")
    (work / "Check.lean").write_text(proof_probe(target, declarations, definitions))
    output = lean("Check.lean")
    require(digest(work / "Solution.pp") == evidence["pp_all_sha256"], f"{target}: type digest mismatch")
    for index, (name, expected) in enumerate(definitions.items()):
        require(digest(work / f"definition-{index}.pp") == expected, f"{name}: definition digest mismatch")
    if compiled:
        print(compiled, end="")
    print(output, end="", flush=True)
    for name, expected in declarations.items():
        pattern = r"^'" + re.escape(name) + r"'\s+depends on axioms:\s*\[([^\]]*)\]$"
        reports = re.findall(pattern, output, re.M)
        require(len(reports) == 1, f"{name}: expected one axiom report")
        actual = {item.strip() for item in reports[0].split(",")}
        require(actual == set(expected) and actual <= AXIOMS, f"{name}: unexpected axiom set {actual}")
    print(f"PASS {result.name} | pp.all {evidence['pp_all_sha256']}", flush=True)


def main():
    results = {path.name: path for path in sorted((ROOT / "results").iterdir()) if path.is_dir()}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fc", type=Path, help="cached checkout of the pinned upstream repository")
    parser.add_argument("results", nargs="*", metavar="RESULT", help="result slugs, default all four")
    parser.add_argument("--lock", type=Path, default=Path(tempfile.gettempdir()) / "formal-math-shelf-lean.lock")
    args = parser.parse_args()
    selected = args.results or list(results)
    require(set(selected) <= results.keys(), "Unknown result slug")
    fc = args.fc.resolve()
    require(command("git", "rev-parse", "HEAD", cwd=fc).strip() == FC, "Unexpected upstream revision")
    manifest = json.loads((fc / "lake-manifest.json").read_text())
    mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
    require(mathlib["rev"] == MATHLIB, "Unexpected Mathlib manifest revision")
    mathlib_path = fc / ".lake" / "packages" / "mathlib"
    require(command("git", "rev-parse", "HEAD", cwd=mathlib_path).strip() == MATHLIB,
            "Unexpected Mathlib checkout revision")
    require((fc / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Unexpected toolchain file")

    with args.lock.open("a") as lock, tempfile.TemporaryDirectory() as tmp:
        fcntl.flock(lock, fcntl.LOCK_EX)
        version = command("lake", "env", "lean", *FLAGS, "--version", cwd=fc)
        require(version.startswith("Lean (version 4.34.1,"), version)
        lake_path = command("lake", "env", "printenv", "LEAN_PATH", cwd=fc).strip()
        paths = [str((fc / part).resolve()) for part in lake_path.split(os.pathsep) if part]
        env = os.environ | {"LEAN_PATH": os.pathsep.join(paths)}
        scratch = Path(tmp)
        graph_cache = scratch / "graph"
        graph_cache.mkdir()
        if any(slug.startswith("wowii-") for slug in selected):
            (graph_cache / GRAPH_DIR).mkdir(parents=True)
            (graph_cache / "lean-toolchain").write_text(TOOLCHAIN + "\n")
            (graph_cache / "lakefile.toml").write_text('name = "graph_dependencies"\n')
            for name in GRAPH_MODULES:
                relative = GRAPH_DIR / f"{name}.lean"
                shutil.copyfile(fc / relative, graph_cache / relative)
                command("lake", "env", "lean", *FLAGS, "-o", str(relative.with_suffix(".olean")),
                        str(relative), cwd=graph_cache, env=env)
        for slug in selected:
            check_result(results[slug], fc, env, graph_cache, scratch)


if __name__ == "__main__":
    main()
