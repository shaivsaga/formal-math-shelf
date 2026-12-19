# Verification receipt

- Scope is upstream proposition.
- Lean `v4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`.
- Formal Conjectures `cf95275ab9c511809aadb90ee53855a2c9054188`.
- Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- The `pp.all` SHA-256 for `WrittenOnTheWallII.GraphConjecture422a.conjecture422a` is `4299f9e6dfdf231f1e4ecedc387b20b5d517a7a4977ca29c122a0c7613f179fa`.
- The declarations below each use `[propext, Classical.choice, Quot.sound]`.

- `WrittenOnTheWallII.GraphConjecture422a.conjecture422a`
- `WrittenOnTheWallII.GraphConjecture422a.conjecture422a_order31`
- `WrittenOnTheWallII.GraphConjecture422a.conjecture422a_order32`

## Subjects

Paths starting with `upstream/` are relative to the root of the pinned upstream checkout after dropping that prefix.

| Path | SHA-256 |
| --- | --- |
| `upstream/lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `upstream/lake-manifest.json` | `10d39659a7f19aa47b943cea514371bbd5722c87777579f01bd8a05e331ea626` |
| `results/wowii-422a/Solution.lean` | `9087a677780ec0da8bf9d09bac0687dd00abf618b3678168158c6435e3d059b1` |
| `upstream/FormalConjectures/WrittenOnTheWallII/GraphConjecture422a.lean` | `626678ce645e467c62fa2c520e36aab018a982e26c27a564f24959b70d08f700` |
| `upstream/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` | `280c9718798d667f2e08836455f16e61821f2002b17a84c8d5f4f58020c53b34` |
| `upstream/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean` | `8b1ab9ad9e91f49fc545c9f8edaef5906015b620469ade3da584df73716191cd` |

## Replay

Run from the shelf root after the [dependency setup](../../README.md#replay).

```sh
sha256sum -c SHA256SUMS.txt
python3 replay.py ../formal-conjectures-replay wowii-422a
```

See [attestation.json](attestation.json) for structured evidence and [lean-credit.md](../../lean-credit.md) for prior art.
