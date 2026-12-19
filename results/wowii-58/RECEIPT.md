# Verification receipt

- Scope is upstream proposition.
- Lean `v4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`.
- Formal Conjectures `cf95275ab9c511809aadb90ee53855a2c9054188`.
- Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- The `pp.all` SHA-256 for `WrittenOnTheWallII.GraphConjecture58.conjecture58` is `c334d963c52a5493850cff8b5f5875298c9516f7996c851945dda3861f1af706`.
- The declarations below each use `[propext, Classical.choice, Quot.sound]`.

- `WrittenOnTheWallII.GraphConjecture58.conjecture58`
- `WrittenOnTheWallII.GraphConjecture58.exists_counterexample_order_N`
- `WrittenOnTheWallII.GraphConjecture58.exists_counterexample_order_26`

## Subjects

Paths starting with `upstream/` are relative to the root of the pinned upstream checkout after dropping that prefix.

| Path | SHA-256 |
| --- | --- |
| `upstream/lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `upstream/lake-manifest.json` | `10d39659a7f19aa47b943cea514371bbd5722c87777579f01bd8a05e331ea626` |
| `results/wowii-58/Solution.lean` | `d3e6853c8ef1fd3807c6a65b2f9df085395b5bffb956b34da641d6c5f7bb17f8` |
| `upstream/FormalConjectures/WrittenOnTheWallII/GraphConjecture58.lean` | `1504ec2fc388032668554fefaeef5e54b4678c96258332d53e8a54e10746e2b4` |
| `upstream/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Induced.lean` | `d4b768ecab84a665f1bda16091ad32943886953fc469f77e3e19c94eb3c9452c` |
| `upstream/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean` | `8b1ab9ad9e91f49fc545c9f8edaef5906015b620469ade3da584df73716191cd` |

## Replay

Run from the shelf root after the [dependency setup](../../README.md#replay).

```sh
sha256sum -c SHA256SUMS.txt
python3 replay.py ../formal-conjectures-replay wowii-58
```

See [attestation.json](attestation.json) for structured evidence and [lean-credit.md](../../lean-credit.md) for prior art.
