# Formal Math Shelf

Unrefereed mathematics checked in Lean `v4.34.1` with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. [Zenodo Concept DOI](https://doi.org/10.5281/zenodo.25416057)

## v0.7.0 · Bollobás–Meir Euclidean TSP bounds · 2026-12-21

[Six standalone Lean bundles](results/bollobas-meir-bounds/README.md) · [Grading and replay receipt](results/bollobas-meir-bounds/RECEIPT.md)

| Lean result | Exact bound | Comparison & scope |
| --- | --- | --- |
| `k = 3`, `n ≤ 4` | `2^(7/2)` (`8√2 ≈ 11.3137`) | Sharp extremal upper bound (attained by the parity tetrahedron). No prior proof found in the five-surface audit. |
| `k = 3`, `n ≤ 5` | `2^(7/2)` (`8√2 ≈ 11.3137`) | Sharp extremal upper bound via pure-kernel certificate (`335` classes, `379` leaves, `24,256` checks). No prior proof found. |
| `k = 3`, all `n` | `169369519/10^7` (`16.9370`) | 4-state cyclic curve; `5.21×` sharper than Gordeev Thm 1.9(a) (`88.18`, `t=1`); below Malykhin–Shchepin Spring + close (`< 18.829`). |
| `k = 4`, all `n` | `1518924509/(2·10^7)` (`75.9462`) | `4.74×` sharper than Gordeev Thm 1.9(a) (`360`, `t=2`); does **not** beat the closed-tour bound (`< 64.999`) implied by Malykhin–Shchepin (`D_4 < 61.936`). |
| `k = 5`, all `n` | `33039360303/10^8` (`330.3936`) | `4.66×` sharper than Gordeev Thm 1.9(a) (`1,540.47`, `t=2`). |
| `k = 6`, all `n` | `2560` | `2.80×` sharper than Gordeev Thm 1.9(a) (`7,168`, `t=3`); below Hilbert×Spring + close (`< 5,412.677`). |

All six bundles match the pinned `tourSum` definition verbatim (`cf95275ab9c511809aadb90ee53855a2c9054188`), passed `grader.py --anti-gaming --reference-mode standalone` and independent `leanchecker` replay in Lean `v4.34.1`, and use only `[propext, Classical.choice, Quot.sound]`. Both unrestricted upstream conjectures in `FormalConjectures/Arxiv/2603.22010/BollobasMeir.lean` remain **OPEN** (`bollobas_meir_three` and `bollobas_meir`).

## v0.6.0 · Ruzsa numbers · 2026-12-21

[Four standalone Lean bundles](results/ruzsa-numbers-bounds-and-certs/README.md) · [Grading and replay receipt](results/ruzsa-numbers-bounds-and-certs/RECEIPT.md)

| Lean result | Coverage |
| --- | --- |
| Exact Rₘ = 6 | 149 base-32 certificates across 72 selected moduli from 46 to 133. Of these, 48 have multiple extremal cardinalities and 17 extend beyond the table in [arXiv:2606.11069](https://arxiv.org/abs/2606.11069). |
| Uniform cap | Rₘ ≤ 192 for every natural m including zero, with gap and parity estimates. |
| Normalized largest gap | Limsup at most 1/5 for bases of cap at most 7, with an explicit finite threshold and modulus comparison. |
| Finite cap | Rₘ ≤ 144 through 100,000 by a seven-prime ladder. The universal parity corollary assumes a global cap of 144. |

### Empirical receipt summaries only

[Separate computational evidence](results/ruzsa-numbers-bounds-and-certs/empirical/README.md) reports 1,736,680,877,282 Ruzsa evaluations and zero higher-chain collisions through `n ≤ 10^28` for SquareRootsOfUnityChains. The latter is computational negative evidence only. Neither summary contributes a proof. No raw sweep data is included.

### Scope and prior bounds

These unrefereed Lean `v4.34.1` results have single-kernel verification and independent `leanchecker` replay. The graded targets use only `propext`, `Classical.choice` and `Quot.sound`. Palomar triple-kernel verification is separate. C++20/`__int128` computations count only as empirical evidence.

The Lean bound of 192 matches Ding–Zhao (2024). The finite 144 theorem covers `m ≤ 100,000`. Ding–Sun–Zhao’s July 2026 preprint [arXiv:2607.06167](https://arxiv.org/abs/2607.06167) already proves **Rₘ ≤ 128 for every positive m**. Neither formalized upper bound is a new mathematical record.

All three asymptotic conjectures in `FormalConjectures/Arxiv/2606.11069/RuzsaNumbers.lean` remain **OPEN** — `extremalSets_different_card`, `extremalSets_largestGap_small` and `extremalSets_even_proportion`. In `SquareRootsOfUnityChains.lean`, `card_A_le_three` remains **OPEN**. No asymptotic conjecture is resolved here.

## Earlier catalogue

The SHA-256 in each row identifies the headline theorem's fully printed `pp.all` type. Each receipt lists the complete set of audited declarations.

| Result | Mathematical outcome | Verification evidence | Explicit non-claims and open remainder |
| --- | --- | --- | --- |
| [WOWII 422a](results/wowii-422a/README.md) | **record-improvement**. Connected counterexamples at 31 and 32, compared with the earlier order 63. | `WrittenOnTheWallII.GraphConjecture422a.conjecture422a`, `WrittenOnTheWallII.GraphConjecture422a.conjecture422a_order31`, and `WrittenOnTheWallII.GraphConjecture422a.conjecture422a_order32`. Standard axioms only. `4299f9e6dfdf231f1e4ecedc387b20b5d517a7a4977ca29c122a0c7613f179fa`. [Receipt](results/wowii-422a/RECEIPT.md) | Minimum counterexample order remains undetermined here. |
| [WOWII 58](results/wowii-58/README.md) | **record-improvement**. Connected counterexamples at every order ≥ 26, adding 26–30 to the earlier family starting at 31. | `WrittenOnTheWallII.GraphConjecture58.conjecture58`, `WrittenOnTheWallII.GraphConjecture58.exists_counterexample_order_N`, and `WrittenOnTheWallII.GraphConjecture58.exists_counterexample_order_26`. Standard axioms only. `c334d963c52a5493850cff8b5f5875298c9516f7996c851945dda3861f1af706`. [Receipt](results/wowii-58/RECEIPT.md) | Minimum counterexample order remains undetermined here. |
| [OEIS A399658](results/oeis-a399658/README.md) | **partial-family**. Exact return times for `2n + 1 = p^e` with full multiplicative order of 2 modulo `p^e`. The extension beyond the OEIS notes concerns `e ≥ 2`. | `OeisA399658.a_eq_of_two_pow_order`. Standard axioms only. `8fa5ed14c57ade603205ffe049cfc8599f506ce9e76cc24e22ab0ed55db27b51`. [Receipt](results/oeis-a399658/RECEIPT.md) | The general lower bound remains open. |
| [Chung's central binomial GCD](results/chung-central-binomial-gcd/README.md) | **partial-bound**. The central-band GCD equals `4n · 3^t` with `0 ≤ t ≤ v₃(r)` for `n = 2^r + 2` and positive `r` divisible by six. Equality with `4n` holds through `r ≤ 2 · 3^44`. | `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_bounded` and `Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_first_period`. Standard axioms only. `cb3407cdd1cbf1a9bc41a0684aa7eb7381c0d5b7f14f538af7180837bb326162`. [Receipt](results/chung-central-binomial-gcd/RECEIPT.md) | Chung's equality for all positive multiples of six remains open. |
| [Erdős 256](results/erdos-256/README.md) | **new-bound**. Distinct-exponent bound `log f*(n) = O(√(n log n))`, removing the `log log n` factor from the Bourgain–Chang comparison. | `Erdos256.erdos_256.variants.bourgain_chang`. Standard axioms only. `ac37fe8486be46efca3051078636468d9c02ec3951640a2f27dbde461bf0ae23`. [Receipt](results/erdos-256/RECEIPT.md) | The repeated-exponent question and unrestricted literature priority remain open. |
| [WOWII 181](results/wowii-181/README.md) | **record-improvement**. Explicit connected counterexample at order 12 with exact internal values. | `WrittenOnTheWallII.GraphConjecture181.conjecture181`. Standard axioms only. `a2a059deb1054507e7ddb0cd1321b8458e78f5b4afa2b71f4a25d99d67314321`. [Receipt](results/wowii-181/RECEIPT.md) | No minimality claim. UHD's known comparison witness has order 21. |
| [WOWII 327](results/wowii-327/README.md) | **exact-minimum**. `IsLeast` proves the exact minimum counterexample order is 12. | `WrittenOnTheWallII.GraphConjecture327.conjecture327`. Standard axioms only. `18a6c250597633a02b61727f6831cd8fed9183e831a87039ac25278f857d9fd0`. [Receipt](results/wowii-327/RECEIPT.md) | Credits the known 12-vertex UHD witness. |
| [WOWII 103](results/wowii-103/README.md) | **exact-minimum**. `IsLeast` proves the exact minimum counterexample order is 11, with all-order validity for gap at least 2. | `WrittenOnTheWallII.GraphConjecture103.conjecture103`. Standard axioms only. `1416bb6c6be68ed0aa9866220b0a3664ab129d56aa402528ea48ddf648aba416`. [Receipt](results/wowii-103/RECEIPT.md) | Credits the known 11-vertex UHD witness. No broader classification is claimed. |
| [Monomial Cayley graphs](results/monomial-cayley-graphs/README.md) | **new-bound**. Four colors for a unit generator of minimal-polynomial degree at most 17. | `Arxiv.«2610.09474».chromaticNumber_le_four_of_natDegree_le_17`. Standard axioms only. `ae57145195b3ae40127513be6698b59c5dd2ef558d55de2afeda91aeb4f2d38b`. [Receipt](results/monomial-cayley-graphs/RECEIPT.md) | Davidson's degree-8 theorem is the comparison. Conjecture 4.7 and the 3-color conjecture remain open. |
| [Factorial separation](results/factorial-separation/README.md) | **new-bound**. A ninefold factorial gap exceeds `n²` for `n ≥ 8` when `256 ∣ k`. | `Arxiv.«2610.25661».quadratic_gap_256_dvd`. Standard axioms only. `935e967e075a8a1faa9af6f6dffb9ed3e75bd395e86aede903ea3624c06e6a94`. [Receipt](results/factorial-separation/RECEIPT.md) | General separation remains open. |

| [Dense half in $K_4$-free graphs](results/dense-half-k4-free/RECEIPT.md) | **audited bound**. `33` Lean `v4.34.1` theorems plus an audited pure-integer certificate with `C⁺ < 0.0671`; 3 bridge links remain open. | `arXiv:2611.07082`; standard axioms `[propext, Classical.choice, Quot.sound]`; [receipt](results/dense-half-k4-free/RECEIPT.md). Concept DOI [10.5281/zenodo.25416057](https://doi.org/10.5281/zenodo.25416057), prior versions [v0.2.0](https://doi.org/10.5281/zenodo.25416058) and [v0.3.0](https://doi.org/10.5281/zenodo.25416348). | The three Lean bridge links to the audited `C⁺` certificate remain open; unrestricted `425/6498` remains open. |
| [Dense half in $K_4$-free graphs (v0.5.0 unconditional)](results/dense-half-k4-free-v050/FINAL_CLOSURE_RECEIPT.md) | **unconditional theorem**. Full Lean `v4.34.1` closure strictly below `0.0671` (`C_cert < 671/10000`), including pure-kernel verification of all 471/471 certificate leaves (`leanchecker` replay PASS) and standalone `grader.py --anti-gaming` PASS. | `Arxiv.«2611.07082».k4_free_balanced_bipartition_0671` (and `_below_0671`); standard axioms `[propext, Classical.choice, Quot.sound]` only; [final receipt](results/dense-half-k4-free-v050/FINAL_CLOSURE_RECEIPT.md) · [grader receipt](results/dense-half-k4-free-v050/grader_v050_receipt.json) · [standalone](results/dense-half-k4-free-v050/standalone/Solution.lean) · [Zenodo v0.5.0 DOI](https://doi.org/10.5281/zenodo.25446410). | Unrestricted `425/6498` conjecture remains open. |

## v0.3.0 staged additions

The following PASS-graded standalone packets are staged for operator review. They preserve explicit limitations and carry no priority claim.

[Degenerate graph coloring](results/deg/README.md) · [Fractional independence bound](results/frac/README.md) · [Finite list identity](results/list/README.md) · [Path graph result](results/path/README.md) · [Additive representation identity](results/sum/README.md) · [Quantitative Morse–Hedlund](results/morse/README.md) · [D-chromatic index bound](results/diamond/README.md) · [Sparse judicious partitions](results/judicious/README.md) · [Locally irregular total coloring](results/local_irregular/README.md)

[Credit, prior art, and search coverage](lean-credit.md)

## Replay

The following replay instructions apply to the earlier catalogue. For v0.6.0 see the [standalone receipt](results/ruzsa-numbers-bounds-and-certs/RECEIPT.md).

Use Linux with Git, Elan, Python 3.9 or newer, and GNU coreutils. From the shelf root, clone the pinned Formal Conjectures checkout beside this repository and fetch the Mathlib cache. The pinned upstream manifest supplies the dependency revisions.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git ../formal-conjectures-replay
git -C ../formal-conjectures-replay checkout --detach cf95275ab9c511809aadb90ee53855a2c9054188
(cd ../formal-conjectures-replay && lake exe cache get)
sha256sum -c SHA256SUMS.txt
python3 replay.py ../formal-conjectures-replay
python3 results/wowii-422a/witnesses.py --check
```

The replay accepts an existing cached checkout at the same revision. It runs each Lean invocation under a shared file lock with `lake env lean -j1 -M8192 -DwarningAsError=true`. It compiles the three graph dependencies and each selected solution in temporary directories, reproduces the type digests and the recorded definition digests, and checks the reported axioms. For a single result, append its directory name to the replay command.

[Apache License 2.0](LICENSE) · [Upstream notice](NOTICE)
