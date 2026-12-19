# Verification receipt

- Scope is scoped exact return-time formula.
- Lean `v4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`.
- Formal Conjectures `cf95275ab9c511809aadb90ee53855a2c9054188`.
- Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- The `pp.all` SHA-256 for `OeisA399658.a_eq_of_two_pow_order` is `8fa5ed14c57ade603205ffe049cfc8599f506ce9e76cc24e22ab0ed55db27b51`.
- The declarations below each use `[propext, Classical.choice, Quot.sound]`.

- `OeisA399658.a_eq_of_two_pow_order`
- `OeisA399658.return_time_upper_bound_of_prime_dvd`
- `OeisA399658.return_time_exists`
- `OeisA399658.return_time_bounds_of_two_pow_order`
- `OeisA399658.return_time_lower_bound_of_two_pow_order`
- `OeisA399658.orderOf_two_prime_pow_of_lift`
- `OeisA399658.orderOf_two_three_pow`
- `OeisA399658.a_three_pow`
- `OeisA399658.return_time_lower_bound_three_pow`
- `OeisA399658.orderOf_two_five_pow`
- `OeisA399658.a_five_pow`
- `OeisA399658.return_time_lower_bound_five_pow`

## Subjects

Paths starting with `upstream/` are relative to the root of the pinned upstream checkout after dropping that prefix.

| Path | SHA-256 |
| --- | --- |
| `upstream/lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `upstream/lake-manifest.json` | `10d39659a7f19aa47b943cea514371bbd5722c87777579f01bd8a05e331ea626` |
| `results/oeis-a399658/Solution.lean` | `520167c3ab124f6253d81695267b81b03ed298502533aee51249aa5975bdc412` |
| `upstream/FormalConjectures/OEIS/399658.lean` | `fadaab0c97909794b9f382bf1d6c74627d054a9f715ff6f8c2ef45b568e311ae` |

## Replay

Run from the shelf root after the [dependency setup](../../README.md#replay).

```sh
sha256sum -c SHA256SUMS.txt
python3 replay.py ../formal-conjectures-replay oeis-a399658
```

See [attestation.json](attestation.json) for structured evidence and [lean-credit.md](../../lean-credit.md) for prior art.
