# Empirical receipt summaries · v0.6.0

`evidence: empirical_compute_only`

**RuzsaNumbers.** The audit summary reports 1,736,680,877,282 verified Ruzsa evaluations over four rounds, exact values through 45 with 84,826 affine orbits, upper bounds for 101–200 and corrected strict coset lower bounds for five prime/cap pairs.

**SquareRootsOfUnityChains.** For [arXiv:2603.17434](https://arxiv.org/abs/2603.17434), the reported overflow-free C++20/`__int128` Vieta–Chebyshev sweep through `n ≤ 10^28` examined 2,154,434,688 k-values and retained 10,460,827 higher-chain rows with zero collisions. This extends the paper’s 10¹⁵ search scale by 13 orders of magnitude. **Computational negative evidence only. This is not a proof.**

The source manifest contains no empirical tables, coset certificates or sweep data. These figures summarize the audit receipt only and contribute no Lean proofs.

## Scope and prior bounds

These unrefereed Lean `v4.34.1` results have single-kernel verification and independent `leanchecker` replay. The graded targets use only `propext`, `Classical.choice` and `Quot.sound`. Palomar triple-kernel verification is separate. C++20/`__int128` computations count only as empirical evidence.

The Lean bound of 192 matches Ding–Zhao (2024). The finite 144 theorem covers `m ≤ 100,000`. Ding–Sun–Zhao’s July 2026 preprint [arXiv:2607.06167](https://arxiv.org/abs/2607.06167) already proves **Rₘ ≤ 128 for every positive m**. Neither formalized upper bound is a new mathematical record.

All three asymptotic conjectures in `FormalConjectures/Arxiv/2606.11069/RuzsaNumbers.lean` remain **OPEN** — `extremalSets_different_card`, `extremalSets_largestGap_small` and `extremalSets_even_proportion`. In `SquareRootsOfUnityChains.lean`, `card_A_le_three` remains **OPEN**. No asymptotic conjecture is resolved here.
