# Balanced Bipartitions in $K_4$-Free Graphs — Release Bundle `v0.4.0`

Target conjecture: `Arxiv.«2611.07082».k4_free_balanced_bipartition` (`FormalConjectures/Arxiv/2611.07082/DenseHalfK4Free.lean`).

## Summary of Results (Honest Scope)

### 1. Audited Pure-Integer Upper-Bound Certificate (Strictly Below `0.0671`)
- **Proven bound (elementary, flag-algebra-free):**
  $$D(G) \le C^+ n^2 + n$$
  $$C^+ = 0.067098629737746009803239156131623043189237364878660144933366052327035560033$$
- **Comparison with published `arXiv:2611.07082v1` theorem:** `0.0671 n² + 5 n^(5/3)` (Buczek, Grzesik, Kuc, Nov 2026). `C⁺` is strictly below `0.0671` by `~1.37 × 10⁻⁶`, with a strictly tighter linear error term (`+ n` vs `+ 5 n^(5/3)`). Note: any unrounded internal SDP constant from the paper was not found in the accessible text.
- **Verification:** `AUDIT_PASS_ZERO_VIOLATIONS` — pure integer/rational arithmetic (`certificates/r5_upper_check.py`, zero floating point in verifier), 24,000 weighted $K_4$-free tests, 728,316 row checks, 28/28 mutations rejected, compact 471-leaf forest (`certificates/r5_small_tree.json`, `certificates/r5_compact_tree.json`), relaxation floor enclosed to 75 decimal digits. An independent 4,359-leaf certificate at `67099/10⁶ = 0.067099` is also included (`certificates/r4_upper_certificate.json`).

### 2. Pinned Lean `v4.34.1` Formalizations (Zero `sorry`, Zero `native_decide`, Zero `bv_decide`)
Toolchain: `leanprover/lean4:v4.34.1` (`formal-conjectures` pin `cf95275ab9c511809aadb90ee53855a2c9054188`).
Axioms: strictly `[propext, Classical.choice, Quot.sound]`.

- **33 externally graded `v4.34.1` declarations (`PASS`):**
  - Universal $K_4$-free upper bound **`2/27 · n² + ⌊(n−1)/2⌋`** (`lean/NeighborhoodBound.lean`: `k4_free_balanced_bipartition_2_27`, `k4_free_balanced_bipartition_2_27_asymptotic`, `weighted_fractional_bisection_2_27`).
  - Exact real-weighted equivalence (`lean/WeightedEquivalence.lean`: `k4_free_asymptotic_iff_weighted`).
  - Sharp two-sided fractional bisection rounding (`lean/FractionalRounding.lean`: `fractional_bisection_round`, additive loss `⌊(n−1)/2⌋`), plus unconditional `425/6498` settlement for all triangle-free graphs (`triangleFree_balanced_bipartition`) and all sparse graphs `|E| ≤ 850/3249 · n²` (`sparse_balanced_bipartition_asymptotic`, 78.5% of the Turán range).
  - Exact extremal five-wheel blow-up (`lean/W5Extremal.lean`, `lean/W5OptimalCounts.lean`): `w5BlowUp_D` (`D = 850 m² = (425/6498)(114 m)²`), quantitative stability gap (`w5_quadratic_gap`), exact 12-profile iff characterization (`w5_optimal_counts`), `w5_asymptotic_sharp` (rules out all `b < 425/6498`), and `weighted_obstruction` bridge.
  - Soundness & bridge engine (`lean/TetrahedralCert.lean`): `evalPoly4_nonneg`, `box_endpoint_sound`, `finite_cover_end_to_end`, and `lean/C_cert_probe.lean` (`C_cert_lt_0671`).
  - Blow-up & refutation infrastructure (`lean/BlowUpFrontier.lean`, `lean/Round2Bridge.lean`).
- **Additional pinned Lean `v4.34.1` verified modules (exit `0`, standard axioms only, zero forbidden tokens):**
  - `lean/GapA_Forest.lean` (`all_471_record_bounds`, `reduced_has_471_leaves`, `C_cert_lt_0671`, `r5_algebra`/`r5_contact`/`r5_lean_data` replay).
  - `lean/GapB_GraphCover.lean` (`67/1000 ≤ C_cert < 671/10000`, `p > 4C → E(X) > 0`).
  - `lean/GapB_FullCover.lean` (maximum weighted-degree `(X, Y, P, R)` split, `P` independent, weighted Mantel/Turán, degree-deficit identity).

### 3. Explicit Remaining Gap to Full End-to-End Lean `v4.34.1` Settlement of `C⁺`
This bundle does **not** claim an unconditional end-to-end Lean `v4.34.1` proof of `k4_free_balanced_bipartition_below_0671`. Three specific formalization steps remain to connect the audited `C⁺` certificate to `Challenge.lean` inside Lean `v4.34.1`:
1. A Lean kernel polynomial interpreter verifying the 20 graph-row identities on all 471 ordinary leaves of `r5_small_tree.json`.
2. Graph-level Lean derivations of the `θ = 1` and `θ = 1/2` variance/ellipse inequalities from the maximizing vertex `u ∈ X`.
3. Graph-level Lean derivation of the triangle-counting inequality `δ ≥ (1/3 − c)(4z − 1)` when `c ≤ 1/3`.

## Replay Commands

```bash
# Verify bundle integrity
sha256sum -c SHA256SUMS.txt

# Re-verify pure-integer C+ certificate (zero floating point in verifier)
cd certificates && python3 -B r5_upper_check.py
```

For Lean `v4.34.1` replay, compile any file in `lean/` against `formal-conjectures` commit `cf95275ab9c511809aadb90ee53855a2c9054188` (`leanprover/lean4:v4.34.1`) with `-j1 -M8192 -DwarningAsError=true`.
