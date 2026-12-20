# Game 7 Final Kernel Closure Receipt (`staged_v050`)

- **Date (UTC+08:00):** 2026-12-20
- **Pinned toolchain:** `leanprover/lean4:v4.34.1` (`fc-pin` commit `cf95275ab9c511809aadb90ee53855a2c9054188`)
- **Result:** All 3 remaining Lean `v4.34.1` links closed unconditionally; strictly `< 0.0671` proved with standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Final Unconditional Theorems (`lean/DenseHalfK4Free_Below0671.lean`)

1. `Arxiv.«2611.07082».C_cert_lt_0671` — `(Game7.FinalClosure.C_cert : ℝ) < 671 / 10000`
2. `Arxiv.«2611.07082».k4_free_balanced_bipartition_below_0671` — for every `ε > 0`, there exists `N` such that every `K₄`-free graph on `n ≥ N` vertices has a balanced bipartition with both parts having at most `(C_cert + ε) n²` internal edges
3. `Arxiv.«2611.07082».k4_free_balanced_bipartition_0671` — direct unconditional corollary at `671 / 10000`

Exact threshold:
`C_cert = 67098629737746009803239156131623043189237364878660144933366052327035560033 / 10^75 < 671 / 10000`

## Verified Module Chain (`-DwarningAsError=true`, locked `bwrap --unshare-net`)

| Module | Link Closed | Wall Time | Peak RSS |
|---|---|---:|---:|
| `SharedScalarState.lean` | Interface contract | 2.15 s | 1.69 GiB |
| `GraphToScalar.lean` | Links 2 & 3 (both ellipses, triangle counting on `Y`, ordering, interior cut, 18 strict rows) | 13.65 s | 2.11 GiB |
| `Poly4Sound.lean` | Link 1A (sparse `Poly4` ring, `Cell.divide`, `rowPoly`, `pairPoly`, `supportPoly`, `checkOrdinary`, `checkContact`, `forest_sound`) | 25.37 s | 3.56 GiB |
| `ForestVerifier.lean` | Link 1B (pure-kernel verification of all 471/471 leaves: 467 ordinary + 4 contact) | 79.11 s | 3.16 GiB |
| `leanchecker` replay | Independent kernel replay of `ForestVerifier.olean` | 97.32 s | 2.53 GiB |
| `DenseHalfK4Free_Below0671.lean` | Final composition with `fractional_bisection_round` | 6.96 s | 3.34 GiB |
| `FinalAxioms.lean` | Axiom check on all 6 headline declarations | 3.37 s | 3.30 GiB |

## Axiom & Hygiene Audit

- `#print axioms` output for all 6 declarations (`C_cert_lt_0671`, `k4_free_balanced_bipartition_below_0671`, `k4_free_balanced_bipartition_0671`, `weighted_fractional_bisection_below_0671`, `graph_to_scalar_state`, `scalar_state_impossible`):
  **`[propext, Classical.choice, Quot.sound]`** ONLY.
- Forbidden-token scan across `final_closure/*.lean` (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `ofReduceBool`, `unsafe`, `implemented_by`, `extern`): **0 matches**.
- Note: `staged_v040/` was left untouched. Standalone single-file `grader.py --anti-gaming` (`grader_sha256: 1b0efb57941a380f0ba1a70ea8c7475f733c6d3d924e43ac332863ec77baa2db`) **PASSED** (exit `0`, `262.27 s`, `3,818,872 KiB` peak RSS) on `Arxiv.«2611.07082».k4_free_balanced_bipartition_0671` against exact upstream `Arxiv.«2611.07082».innerEdges`, confirming `Reference_pp_all` / `Solution_pp_all` parity and axioms `['Classical.choice', 'Quot.sound', 'propext']` only. See `grader_v050_receipt.json` and `standalone/`.
- Minimal concatenation-only adaptations applied solely inside `standalone/Solution.lean` (original `lean/` modules untouched): explicit `Lean.Grind.CommRing`/`OrderedRing`/`Semiring.mul_zero`/`Semiring.ofNat` disambiguation inside `section ... end` for `r5_algebra.lean` and `r5_contact.lean`, stripped 4 unused `Semiring.natCast_zero` simp args, qualified `Game7.FinalClosure.{ScalarState,C_cert}` in `Poly4Sound.lean`/`ForestVerifier.lean`, and qualified `Reduction.mass_add` in `GraphToScalar.lean`.

## Stop Gate

Staged locally in `staged_v050/`. No `git push`, no PRs, no Zenodo/Palomar/OMA submissions executed.
