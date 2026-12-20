# Credit and prior art

## Ruzsa numbers and square roots of unity · v0.6.0 · 2026-12-21

The Formal Conjectures authors supplied the Lean definitions at revision `cf95275ab9c511809aadb90ee53855a2c9054188`. The four standalone bundles use those definitions. The comparisons below cover the cited papers and make no broader priority claim.

- Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu and Xiamiao Zhao, *Adjacent comparison bounds and extremal sets for Ruzsa numbers* ([arXiv:2606.11069](https://arxiv.org/abs/2606.11069)). The 149 certificates cover 72 selected moduli from 46 to 133, including 17 beyond the paper’s table through `m = 100`. The 1/5 gap estimate strengthens Proposition 5.4’s 1/2 for extremal sets under the extra hypothesis Rₘ ≤ 7.
- Y. Ding and L. Zhao, *A new upper bound on Ruzsa’s numbers on the Erdős–Turán conjecture*, International Journal of Number Theory 20 (2024), 1515–1523. Their published uniform bound is 192.
- Yuchen Ding, Yu-Chen Sun and Lilu Zhao, *An improved upper bound on the Ruzsa number* ([arXiv:2607.06167](https://arxiv.org/abs/2607.06167), July 2026). Their bound of 128 supersedes the numerical benchmark of 192.
- Srikanth Cherukupally ([arXiv:2603.17434](https://arxiv.org/abs/2603.17434)) formulated the cardinality conjecture and reported computations below 10¹⁵. The separate audit summary reports zero collisions through `n ≤ 10^28`. This computational negative evidence provides no proof.

## Scope and prior bounds

These unrefereed Lean `v4.34.1` results have single-kernel verification and independent `leanchecker` replay. The graded targets use only `propext`, `Classical.choice` and `Quot.sound`. Palomar triple-kernel verification is separate. C++20/`__int128` computations count only as empirical evidence.

The Lean bound of 192 matches Ding–Zhao (2024). The finite 144 theorem covers `m ≤ 100,000`. Ding–Sun–Zhao’s July 2026 preprint [arXiv:2607.06167](https://arxiv.org/abs/2607.06167) already proves **Rₘ ≤ 128 for every positive m**. Neither formalized upper bound is a new mathematical record.

All three asymptotic conjectures in `FormalConjectures/Arxiv/2606.11069/RuzsaNumbers.lean` remain **OPEN** — `extremalSets_different_card`, `extremalSets_largestGap_small` and `extremalSets_even_proportion`. In `SquareRootsOfUnityChains.lean`, `card_A_le_three` remains **OPEN**. No asymptotic conjecture is resolved here.
