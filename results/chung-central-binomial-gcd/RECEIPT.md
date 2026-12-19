# Verification receipt

- Scope is scoped central-band GCD bound.
- Lean `v4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`.
- Formal Conjectures `cf95275ab9c511809aadb90ee53855a2c9054188`.
- Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- The `pp.all` SHA-256 for `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_bounded` is `cb3407cdd1cbf1a9bc41a0684aa7eb7381c0d5b7f14f538af7180837bb326162`.
- The declarations below each use `[propext, Classical.choice, Quot.sound]`.

- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_bounded`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_up_to_three`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_iff`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_of_first`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_of_minFac`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_of_prime`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_mod270`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_first_period`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_outside`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_of_digit_sum`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_exceptions`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_factorization`
- `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_186`
- `Arxiv.«2612.11603».no_bounded_witness_mod54`
- `Arxiv.«2612.11603».no_bounded_witness_mod270`

## Subjects

Paths starting with `upstream/` are relative to the root of the pinned upstream checkout after dropping that prefix.

| Path | SHA-256 |
| --- | --- |
| `upstream/lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `upstream/lake-manifest.json` | `10d39659a7f19aa47b943cea514371bbd5722c87777579f01bd8a05e331ea626` |
| `results/chung-central-binomial-gcd/Solution.lean` | `f2737303b6c23075a3a8b8cc6d2133f14196e06f4f389394e4757089281c486d` |
| `upstream/FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean` | `90ea835ebb7fed62a854dc191ba684065ccfc2950c6d9e13b309567753c1c5a4` |

## Replay

Run from the shelf root after the [dependency setup](../../README.md#replay).

```sh
sha256sum -c SHA256SUMS.txt
python3 replay.py ../formal-conjectures-replay chung-central-binomial-gcd
```

See [attestation.json](attestation.json) for structured evidence and [lean-credit.md](../../lean-credit.md) for prior art.
