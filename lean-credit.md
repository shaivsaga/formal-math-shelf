# Lean credit and prior art

The Formal Conjectures Authors supplied applicable statement definitions under Apache-2.0. The replay pin is `cf95275ab9c511809aadb90ee53855a2c9054188`. The prior-art screen reviewed upstream main at `91839669670238b39ab49b4fecf1d7eac91fc532`. The four relevant statement files matched the replay pin. [Replay pin](https://github.com/google-deepmind/formal-conjectures/tree/cf95275ab9c511809aadb90ee53855a2c9054188) · [Screened main](https://github.com/google-deepmind/formal-conjectures/tree/91839669670238b39ab49b4fecf1d7eac91fc532)

| Result | Prior art reviewed 2026-12-19 (UTC) | Coverage of this result |
| --- | --- | --- |
| WOWII 422a | Akmal Bakhodirov's 63-vertex Fano-plane refutation, `PALOMAR-2026-12-03-000106`, is recorded on upstream main. The UHD comments supplied no smaller witness in the review. [Upstream](https://github.com/google-deepmind/formal-conjectures/blob/91839669670238b39ab49b4fecf1d7eac91fc532/FormalConjectures/WrittenOnTheWallII/GraphConjecture422a.lean) · [Registry](https://data.palomar-registry.org/api/v1/results?q=422a) · [UHD comments](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) | Connected witnesses at orders 31 and 32. Minimum order remains undetermined here. |
| WOWII 58 | Upstream main records a 79-vertex witness and links an external proof. Upstream PR #4634 by hypnopump gives a 31-vertex witness. UHD credits Quinn Isele and presents three families whose smallest reported member has order 31. [Upstream](https://github.com/google-deepmind/formal-conjectures/blob/91839669670238b39ab49b4fecf1d7eac91fc532/FormalConjectures/WrittenOnTheWallII/GraphConjecture58.lean) · [PR #4634](https://github.com/google-deepmind/formal-conjectures/pull/4634) · [UHD counterexamples](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjecture-58-counterexamples.pdf) | Every order at least 26, adding orders 26–30. Minimum order remains undetermined here. |
| OEIS A399658 | Ferudun's OEIS notes give existence, the prime-divisor upper bound, and the exponent-one case. [OEIS notes](https://oeis.org/A399658) · [Upstream](https://github.com/google-deepmind/formal-conjectures/blob/91839669670238b39ab49b4fecf1d7eac91fc532/FormalConjectures/OEIS/399658.lean) | Exact prime-power family for `e ≥ 2` with full multiplicative order. The general lower bound remains open. |
| Chung's central binomial GCD | Chan-Liang Chung posed the full equality in arXiv:2612.11603. [arXiv](https://arxiv.org/abs/2612.11603) · [Upstream](https://github.com/google-deepmind/formal-conjectures/blob/91839669670238b39ab49b4fecf1d7eac91fc532/FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean) | An upper bound on the extra 3-adic factor and equality through `2 · 3^44` for positive multiples of six. The full equality remains open. |

## Search coverage and limits

The 2026-12-19 review compared upstream files and searched open upstream PR titles and bodies by problem identifier, including the WOWII collection. It consulted the Palomar registry (revisions 3091 for the graph entries and 3099 for the other entries), Open Math Agents proof paths, the Left to Solve solved feed, and bounded OpenAlex and DataCite metadata searches. The literature screen used UHD for the WOWII items, the OEIS notes for A399658, and Chung's paper for the central band. [Open Math Agents tree](https://api.github.com/repos/lefttosolve2/open-math-agents/git/trees/b764426f5ebc5403ef237c84fee1f8b5de82268a) · [Left to Solve feed](https://lefttosolve.com/api/solved) · [OpenAlex](https://openalex.org/) · [DataCite](https://datacite.org/)

A raw GitHub request for Open Math Agents was rate-limited. The review used the GitHub tree API for the path survey. Identifier, path, and bounded metadata searches can miss renamed work, unindexed discussions, unpublished work, and proofs in other languages. The audit did not replay external proofs or establish priority. WOWII type comparisons concern the upstream propositions. The OEIS and Chung comparisons concern the scoped propositions stated here.

## Added results reviewed 2026-12-19 (UTC)

| Result | Prior art and credit | Coverage and limits |
| --- | --- | --- |
| Erdős 256 | Credit Bourgain–Chang, *On a paper of Erdős and Szekeres* (2018), for the named distinct-exponent bound. The Formal Conjectures statement and applicable definitions are under Apache-2.0. | The staged result proves the distinct-exponent `log f*(n) = O(√(n log n))` bound and a finite construction. The `log log n` factor is removed in this scope. The original repeated-exponent question, full literature priority, and external-proof verification remain open. |
| WOWII 181 | Credit the Formal Conjectures Authors for the graph statement and definitions, and UHD for the known 21-vertex comparison witness. The audit was dated 2026-12-19. | The staged result gives a connected order-12 counterexample and exact internal values. It makes no minimality claim. Bounded searches can miss renamed work, unindexed discussions, unpublished work, and proofs in other languages. |
| WOWII 327 | Credit the Formal Conjectures Authors for the graph statement and definitions, and the known 12-vertex UHD witness credited in the problem context. The audit was dated 2026-12-19. | The staged result proves the stated counterexample and exact minimum order 12 via `IsLeast`. It does not claim a classification beyond those declarations. |
| WOWII 103 | Credit the Formal Conjectures Authors for the graph statement and definitions, and the known 11-vertex UHD witness credited in the problem context. The audit was dated 2026-12-19. | The staged result proves exact minimum order 11 and validity at every order for gap at least 2. It does not claim a broader classification. |
| Monomial Cayley graphs | Credit the Formal Conjectures Authors for the applicable definitions. Jonathan Davidson, arXiv:2610.09474, Theorem 4.9 gives four colors through degree 8. | The staged theorem extends the four-color bound to degree at most 17 in the stated local scope. Unrestricted Conjecture 4.7 and the 3-color conjecture remain open. |
| Factorial separation | Credit the Formal Conjectures Authors for the applicable definitions. Credit Valmir Krasniqi for the related problem, Kevin Buehler for the finite verification record, and TheMathTurtle for the related general Lean comparison. | The staged theorem proves a quadratic gap for all `n ≥ 8` when `256 ∣ k`. It does not establish general separation or the stronger linear claim. |

The added audits used bounded searches and did not independently replay external proofs. They can miss renamed work, unindexed discussions, unpublished results, and proofs in other languages. The comparison statements are limited to the declarations and scopes recorded in each receipt.

## v0.3.0 additions

Nine PASS-graded standalone packets were staged from cleared local receipts. Their individual files state the checked declarations and explicit non-claims. No priority claim is made.

## Dense half in $K_4$-free graphs

The `dense-half-k4-free` bundle formalizes the `arXiv:2611.07082v1` benchmark by Buczek, Grzesik, and Kuc, *Seeking the dense half in $K_4$-free graphs*. It credits József Balogh, Felix Christian Clemen, and Bernard Lidický for the problem statement and partition conjectures, Xu–Zhang for the previous `0.074 n²` upper bound and the disproof of the original `n²/16` conjecture, and Bernard Lidický's CSDP flag-algebra program and Ignacy Buczek's modifications for the published `0.0671 n² + 5 n^(5/3)` result and the `425/6498` five-wheel construction. The triangle-free subcase is credited to prior OMA community work.

The release contains `33/33` externally graded Lean `v4.34.1` declarations with only `[propext, Classical.choice, Quot.sound]`, and an audited pure-integer certificate proving `D(G) ≤ C⁺ n² + n` for `C⁺ = 0.06709862973774600980... < 0.0671`. The certificate is not presented as an unconditional Lean closure of `k4_free_balanced_bipartition_below_0671`. Three bridge links remain open: the 20-row polynomial interpreter over the 471 leaves, graph-level `θ = 1` and `θ = 1/2` variance ellipses, and the triangle-counting inequality `δ ≥ (1/3 - c)(4z - 1)` for `c ≤ 1/3`. The unrestricted `425/6498` problem remains open.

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
