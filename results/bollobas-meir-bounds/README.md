# Bollobás–Meir Euclidean TSP Bounds (Dimensions 3–6)

Six unrefereed standalone Lean `v4.34.1` proofs verified against pinned Formal Conjectures (`cf95275ab9c511809aadb90ee53855a2c9054188`, `FormalConjectures/Arxiv/2603.22010/BollobasMeir.lean`).

Every theorem matches the pinned `tourSum` definition verbatim, passed `grader.py --anti-gaming --reference-mode standalone` (exit `0`) and independent `leanchecker` replay (exit `0`), and depends only on the standard axioms `[propext, Classical.choice, Quot.sound]` (`certificate` lemmas use `[propext]` only).

## Headline Results

| Bundle | Declaration (`Arxiv.«2603.22010».`) | Exact Bound | Decimal | Best Literature-Based Bound Found | Gordeev Thm 1.9(a) | Notes |
|---|---|---:|---:|---:|---:|---|
| `n4` | `bollobas_meir_three_of_card_le_four` | `2^(7/2)` (`n ≤ 4`) | `11.3137` | None found | — | Sharp extremal (`8√2` attained by parity tetrahedron) |
| `n5` | `bollobas_meir_three_of_card_le_five` | `2^(7/2)` (`n ≤ 5`) | `11.3137` | None found | — | Sharp extremal; 335 classes, 379 leaves, 24,256 checks |
| `3d_v20` | `bollobas_meir_three_bound_16_937` | `169369519/10^7` | `16.9370` | `< 18.829` (Malykhin–Shchepin Spring + close) | `88.1816` (`t=1`) | 4-state cyclic curve; `5.21×` sharper than Gordeev |
| `4d_v20` | `bollobas_meir_four_bound_75_946` | `1518924509/2·10^7` | `75.9462` | `< 64.999` (Malykhin–Shchepin + close) | `360` (`t=2`) | Beats Gordeev `4.74×`; does **not** beat M–S `< 65` |
| `5d_v20` | `bollobas_meir_five_bound_330_394` | `33039360303/10^8` | `330.3936` | `1,540.47` (Gordeev) | `1,540.47` (`t=2`) | `4.66×` sharper than Gordeev |
| `6d_v20` | `bollobas_meir_six_bound_2560` | `2560` | `2560.0` | `< 5,412.677` (Hilbert×Spring + close) | `7,168` (`t=3`) | `2.80×` sharper than Gordeev |

## Explicit Non-Claims

- Both unrestricted upstream conjectures in `FormalConjectures/Arxiv/2603.22010/BollobasMeir.lean` remain **OPEN**: `bollobas_meir_three` (`2^(7/2) = 8√2` for all finite `X ⊆ [0,1]^3`) and `bollobas_meir` (`2 k^(k/2)` for all `k ≥ 4`).
- In dimension `k = 4`, our Lean-verified bound (`75.9462`) improves Gordeev Theorem 1.9(a) (`360`) by `4.74×`, while Malykhin–Shchepin's published dilation (`D_4 < 61.936`, [arXiv:2103.07344](https://arxiv.org/abs/2103.07344)) already implies a smaller closed-tour constant (`< 64.999`).
- All six bundles are verified under `--reference-mode standalone` and single-kernel Lean `v4.34.1` plus `leanchecker` replay. Palomar triple-kernel verification is separate.
- The `6d_v20` source uses `set_option linter.constructorNameAsVariable false` solely to satisfy Lean `4.34.1` `-DwarningAsError=true` on local `k` binders.

See [RECEIPT.md](RECEIPT.md) for full compile times, replay times, and SHA-256 digests.
