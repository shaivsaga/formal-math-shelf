# Ruzsa number bounds and exact certificates · v0.6.0

[Verification receipt](RECEIPT.md) · [Credit and prior art](lean-credit.md) · [Empirical receipt summaries](empirical/README.md)

Each subdirectory is a separate standalone bundle. The solutions share declarations and must be considered individually.

## Four standalone Lean bundles

For a positive modulus m, Rₘ is the least possible maximum number of ordered representations of a residue as a sum of two elements of an additive basis modulo m.

- **Exact values.** [`ruzsa_exact_certs_72`](lean/ruzsa_exact_certs_72/) supplies 149 pure-kernel base-32 certificates for Rₘ = 6 across 72 selected moduli from 46 to 133. For 48 moduli the witnesses give more than one extremal cardinality. Seventeen moduli extend beyond the table through 100 in [arXiv:2606.11069](https://arxiv.org/abs/2606.11069) — 101–112, 114–115, 117, 127 and 133.
- **Uniform bound.** [`ruzsa_cap_192`](lean/ruzsa_cap_192/) proves `ruzsaNumber m ≤ 192` for every natural m, including zero. For extremal sets at positive m, the normalized largest gap is at most `1/2 + 1/(2m)`. For even positive m the absolute bias in the proportion of even elements is at most `√(95/388)`.
- **Conditional gap improvement.** In [`ruzsa_gap_fifth`](lean/ruzsa_gap_fifth/), `gap_fifth_uniform` bounds the limsup of G(A)/m by 1/5 for bases of cap at most 7. This sharpens Proposition 5.4’s 1/2 for extremal sets along moduli with Rₘ ≤ 7. For positive integer t, the bound is `1/5 + 2/t` once `m ≥ (7t(225(4t+1)²+2))² + 6`. The bundle also proves `IsBounded.lift_modulus` and `ruzsaNumber_comparison` for `0 < q ≤ m ≤ 4q`.
- **Finite bound.** [`ruzsa_cap_144_finite`](lean/ruzsa_cap_144_finite/) proves Rₘ ≤ 144 through 100,000 via the prime ladder 29, 37, 47, 61, 79, 103, 137. `extremalSets_gap_cap_144` holds for every positive modulus. `parity_corollary_cap144` assumes a universal cap of 144. Completing that universal Lean argument still requires a prime-interval estimate for (5k, 7k] in the relevant range.

## Scope and prior bounds

These unrefereed Lean `v4.34.1` results have single-kernel verification and independent `leanchecker` replay. The graded targets use only `propext`, `Classical.choice` and `Quot.sound`. Palomar triple-kernel verification is separate. C++20/`__int128` computations count only as empirical evidence.

The Lean bound of 192 matches Ding–Zhao (2024). The finite 144 theorem covers `m ≤ 100,000`. Ding–Sun–Zhao’s July 2026 preprint [arXiv:2607.06167](https://arxiv.org/abs/2607.06167) already proves **Rₘ ≤ 128 for every positive m**. Neither formalized upper bound is a new mathematical record.

All three asymptotic conjectures in `FormalConjectures/Arxiv/2606.11069/RuzsaNumbers.lean` remain **OPEN** — `extremalSets_different_card`, `extremalSets_largestGap_small` and `extremalSets_even_proportion`. In `SquareRootsOfUnityChains.lean`, `card_A_le_three` remains **OPEN**. No asymptotic conjecture is resolved here.
