import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Shared Scalar Interface Contract for Game 7 Final Closure

This file locks the exact shared types and definitions between:
- Worker 1 (`ForestVerifier.lean`): proves `scalar_state_impossible : ScalarState → False`
- Worker 2 (`GraphToScalar.lean`): proves `graph_to_scalar_state : ... → ScalarState`

All formulas match `r5_lean_spec.md` Sections 1–4 and `r4_upper_check.py` exactly.
-/

namespace Game7.FinalClosure

/-- Exact certified rational threshold `C⁺` matching `r5_lean_data.compactBound`
and `GapB_GraphCover.C_cert`. -/
def C_cert_rat : ℚ :=
  67098629737746009803239156131623043189237364878660144933366052327035560033 / 10 ^ 75

/-- Slightly smaller exterior rational threshold `C₀` matching `r5_lean_data.compactExteriorCost`,
used to keep kernel integer arithmetic compact on the 467 ordinary leaves. -/
def C_ext_rat : ℚ :=
  3354931486887 / 50000000000000

/-- Real value of the certified threshold `C⁺`. -/
noncomputable def C_cert : ℝ := (C_cert_rat : ℝ)

/-- Real value of the exterior threshold `C₀`. -/
noncomputable def C_ext : ℝ := (C_ext_rat : ℝ)

theorem C_cert_lower : (67 : ℝ) / 1000 ≤ C_cert := by
  unfold C_cert C_cert_rat
  norm_num

theorem C_cert_lt_0671 : C_cert < (671 : ℝ) / 10000 := by
  unfold C_cert C_cert_rat
  norm_num

theorem C_ext_lt_C_cert : C_ext < C_cert := by
  unfold C_ext C_ext_rat C_cert C_cert_rat
  norm_num

theorem C_ext_lower : (1 : ℝ) / 16 < C_ext := by
  unfold C_ext C_ext_rat
  norm_num

/-- Side selector `χ(x, t)`: `t²` when `S = P` (`indep = true`), `x²` when `T = P`. -/
def chi (indep : Bool) (x t : ℝ) : ℝ :=
  if indep then t ^ 2 else x ^ 2

/-- Density row `J` (slot 0). -/
def rowJ (C a b c d R g h z : ℝ) : ℝ :=
  d * c - 4 * C + R ^ 2 * g + a * b * h - c ^ 2 * z

/-- Left cut row `L(q)`. -/
noncomputable def rowL (indep : Bool) (C q g z : ℝ) : ℝ :=
  let m := 1 / 2 - q
  m * q - C + chi indep m 0 * g + q ^ 2 * z

/-- Right cut row `U(q)`. -/
noncomputable def rowU (indep : Bool) (C a b c q g h z : ℝ) : ℝ :=
  let m := 1 / 2 - q
  let n := a - m
  let e' := c - q
  (n + b) * e' - C + chi indep n b * g + n * b * h + e' * (e' - 2 * c) * z

/-- Other cut row `V` (used only in the small regime, slots 7, 8, 17, 18). -/
def rowV (indep : Bool) (C b c r g z : ℝ) : ℝ :=
  b * (r * c - C) + b * chi indep 0 r * g + c ^ 2 * (b - 2 * r) * z

/-- Base row value for slot `j % 10` (0..9), before any triangle-domain shift. -/
noncomputable def baseRowVal (indep : Bool) (C a b c d r y y0 g h z : ℝ) (j : ℕ) : ℝ :=
  let m := 1 / 2 - y
  let m0 := 1 / 2 - y0
  let e := c - y
  let e0 := c - y0
  let R := if indep then b else a
  match j with
  | 0 => rowJ C a b c d R g h z
  | 1 => rowL indep C y g z
  | 2 => rowL indep C c g z
  | 3 => e * rowL indep C y g z + y * rowU indep C a b c y g h z
  | 4 => (m0 * e0) * rowL indep C y g z + (m * y) * rowU indep C a b c y0 g h z
  | 5 => (m * e) * rowL indep C c g z + (r * c) * rowU indep C a b c y g h z
  | 6 => (m0 * e0) * rowL indep C c g z + (r * c) * rowU indep C a b c y0 g h z
  | 7 => (a * r * c) * rowL indep C y g z + (m * y) * rowV indep C b c r g z
  | 8 => (a * r * c) * rowL indep C c g z + (r * c) * rowV indep C b c r g z
  | 9 => rowU indep C a b c y0 g h z + m0 * e0
  | _ => 0

/-- Deficit multiplier `κ_j` for slot `j % 10` (0..9). -/
noncomputable def rowKappa (c r y y0 : ℝ) (j : ℕ) : ℝ :=
  let m := 1 / 2 - y
  let e := c - y
  let e0 := c - y0
  match j with
  | 0 => c
  | 1 => 0
  | 2 => 0
  | 3 => e * y
  | 4 => (m * y) * e0
  | 5 => (r * c) * e
  | 6 => (r * c) * e0
  | 7 => (m * y) * (r * c)
  | 8 => (r * c) * (r * c)
  | 9 => e0
  | _ => 0

/-- Full 20-slot row value at threshold `C` (slots 10..19 apply the triangle shift
`κ * (1/3 - c) * (1 - 4z)`). -/
noncomputable def rowVal (indep : Bool) (C a b c d r y y0 g h z : ℝ) (j : ℕ) : ℝ :=
  let base := baseRowVal indep C a b c d r y y0 g h z (j % 10)
  if j < 10 then base
  else base + rowKappa c r y y0 (j % 10) * (1 / 3 - c) * (1 - 4 * z)

/-- The `θ = 1` ellipse quadratic `Q₁(P, R, g, k)` with `k = 1 - h`. -/
def ellipseQ1 (P R g k : ℝ) : ℝ :=
  4 * R ^ 2 * g ^ 2 - 2 * (2 * P * R) * g * k + P * (P + R) * k ^ 2 +
    4 * P * R * g - P * (P + R) * k

/-- The `θ = 1/2` ellipse quadratic `Q_{1/2}(P, R, g, k)` (scaled by 8) with `k = 1 - h`. -/
def ellipseQHalf (P R g k : ℝ) : ℝ :=
  36 * R ^ 2 * g ^ 2 - 2 * (12 * P * R) * g * k + (4 * P ^ 2 + 8 * P * R) * k ^ 2 +
    (24 * P * R - R ^ 2) * g - (4 * P ^ 2 + 8 * P * R) * k

/-- Canonical scalar state produced by a failing weighted `K₄`-free graph at `C_cert`
and refuted by the 471-leaf forest certificate. -/
structure ScalarState where
  indep : Bool
  large : Bool
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  r : ℝ
  y : ℝ
  y0 : ℝ
  e : ℝ
  g : ℝ
  h : ℝ
  z : ℝ
  delta : ℝ
  ha_pos : 0 < a
  hb_pos : 0 < b
  hc_pos : 0 < c
  hr_pos : 0 < r
  hsum_abc : a + b + c = 1
  hd_eq : d = 1 - c
  hr_eq : r = 1 / 2 - c
  he_eq : e = c - y
  hy0_eq : y0 = if large then 0 else 1 / 2 - a
  hregime_large : large = true → (1 : ℝ) / 2 ≤ a
  hregime_small : large = false → a < 1 / 2 ∧ b < 1 / 2
  hy_gt_y0 : y0 < y
  hy_lt_c : y < c
  hg_nonneg : 0 ≤ g
  hg_le : g ≤ 1 / 4
  hh_nonneg : 0 ≤ h
  hh_le : h ≤ 1
  hz_nonneg : 0 ≤ z
  hz_le : z ≤ 1 / 3
  hdelta_nonneg : 0 ≤ delta
  hellipse1 :
    ellipseQ1 (if indep then a else b) (if indep then b else a) g (1 - h) ≤ 0
  hellipseHalf :
    ellipseQHalf (if indep then a else b) (if indep then b else a) g (1 - h) ≤ 0
  htriangle : c ≤ 1 / 3 → (1 - 3 * c) * (4 * z - 1) ≤ 3 * delta
  hrows : ∀ j : ℕ, j < 20 → j ≠ 11 → j ≠ 12 →
    (large = true → j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 17 ∧ j ≠ 18) →
    (10 ≤ j → c ≤ 1 / 3) →
    0 < rowVal indep C_cert a b c d r y y0 g h z j

end Game7.FinalClosure
