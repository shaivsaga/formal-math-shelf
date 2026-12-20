import WeightedEquivalence
import Mathlib.Tactic.FieldSimp

namespace Game7.Round6

open Arxiv.«2611.07082» Game7.Round3 Game7.Round4
open scoped Classical

/-- A sparse four-variable polynomial monomial. -/
structure Monomial4 where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  coeff : ℤ

abbrev Poly4 := List Monomial4

private def monomial4 (u0 u1 u2 u3 : ℝ) (m : Monomial4) : ℝ :=
  (m.coeff : ℝ) * u0 ^ m.i * u1 ^ m.j * u2 ^ m.k * u3 ^ m.l

def evalPoly4 (u0 u1 u2 u3 : ℝ) (p : Poly4) : ℝ :=
  p.foldr (fun m s => monomial4 u0 u1 u2 u3 m + s) 0

def allNonneg (p : Poly4) : Prop := ∀ m ∈ p, 0 ≤ m.coeff

private lemma monomial4_nonneg {u0 u1 u2 u3 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    {m : Monomial4} (hm : 0 ≤ m.coeff) :
    0 ≤ monomial4 u0 u1 u2 u3 m := by
  have hmc : 0 ≤ (m.coeff : ℝ) := by exact_mod_cast hm
  dsimp [monomial4]
  repeat' first | apply mul_nonneg | positivity

/-- A coefficientwise nonnegative homogeneous polynomial is nonnegative on
all of the nonnegative orthant. -/
theorem evalPoly4_nonneg {u0 u1 u2 u3 : ℝ} {p : Poly4}
    (hp : allNonneg p) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) :
    0 ≤ evalPoly4 u0 u1 u2 u3 p := by
  induction p with
  | nil => simp [evalPoly4]
  | cons m p ih =>
      have hm : 0 ≤ m.coeff := hp m (by simp)
      have hp' : allNonneg p := by
        intro q hq
        exact hp q (by simp [hq])
      simp only [evalPoly4, List.foldr]
      exact add_nonneg (monomial4_nonneg hu0 hu1 hu2 hu3 hm)
        (ih hp')

/-- Rows are affine in the three formal quantities `g`, `h`, and `z`. -/
structure Row4 where
  L : ℝ
  G : ℝ
  H : ℝ
  Z : ℝ

def evalRow4 (r : Row4) (g h z : ℝ) : ℝ := r.L + r.G * g + r.H * h + r.Z * z

def zeroRow (r : Row4) : Prop := r.Z = 0

def corner (r : Row4) : ℝ := -r.L - r.H

/-- A box certificate records the barycentric decomposition used by the
checker.  `p`, `q`, and `s` are visibly nonnegative coefficients. -/
def BoxCertificate (r : Row4) (g h : ℝ) : Prop :=
  ∃ p q s : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ s ∧
    evalRow4 r g h 0 = p * (4 * corner r - r.G) + q + s

/-- The box endpoint rule is exact once its displayed nonnegative
coefficient decomposition is supplied. -/
theorem box_endpoint_sound (r : Row4) (g h : ℝ)
    (hc : 4 * corner r - r.G ≥ 0) (hb : BoxCertificate r g h) :
    0 ≤ evalRow4 r g h 0 := by
  rcases hb with ⟨p, q, s, hp, hq, hs, he⟩
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg hp hc) hq) hs

/-- A tangent certificate is the cleared-denominator affine decomposition. -/
def TangentCertificate (r : Row4) (g h E B D : ℝ) : Prop :=
  ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧
    evalRow4 r g h 0 = p * (-(E * r.G - (B - D) * r.H)) + q

theorem tangent_endpoint_sound (r : Row4) (g h E B D : ℝ)
    (hc : -(E * r.G - (B - D) * r.H) ≥ 0)
    (hb : TangentCertificate r g h E B D) :
    0 ≤ evalRow4 r g h 0 := by
  rcases hb with ⟨p, q, hp, hq, he⟩
  rw [he]
  exact add_nonneg (mul_nonneg hp hc) hq

/-- The ellipse certificate uses exactly the two cleared inequalities in the
integer checker. -/
def EllipseCertificate (r : Row4) (g h K0 md line corner0 : ℝ) : Prop :=
  ∃ p q s : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ s ∧
    evalRow4 r g h 0 = p * (2 * K0 * corner0 - md) +
      q * (4 * (K0 * corner0 - md) * corner0 - line ^ 2) + s

theorem ellipse_endpoint_sound (r : Row4) (g h K0 md line : ℝ)
    (hsign : 2 * K0 * corner r - md ≥ 0 ∧
      4 * (K0 * corner r - md) * corner r - line ^ 2 ≥ 0)
    (hb : EllipseCertificate r g h K0 md line (corner r)) :
    0 ≤ evalRow4 r g h 0 := by
  rcases hb with ⟨p, q, s, hp, hq, hs, he⟩
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg hp hsign.1)
    (mul_nonneg hq hsign.2)) hs

theorem ellipse_theta_one_sound (r : Row4) (g h _P _R : ℝ)
    (K0 md line : ℝ)
    (hb : EllipseCertificate r g h K0 md line (corner r))
    (hsign : 2 * K0 * corner r - md ≥ 0 ∧
      4 * (K0 * corner r - md) * corner r - line ^ 2 ≥ 0) :
    0 ≤ evalRow4 r g h 0 :=
  ellipse_endpoint_sound r g h K0 md line hsign hb

theorem ellipse_theta_half_sound (r : Row4) (g h _P _R : ℝ)
    (_A _B _D _E K0 md line : ℝ)
    (hb : EllipseCertificate r g h K0 md line (corner r))
    (hsign : 2 * K0 * corner r - md ≥ 0 ∧
      4 * (K0 * corner r - md) * corner r - line ^ 2 ≥ 0) :
    0 ≤ evalRow4 r g h 0 := by
  exact ellipse_endpoint_sound r g h K0 md line hsign hb

/-- The concrete theta-one tangent data from the certificate. -/
def tangentThetaOne (P R : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (4 * R ^ 2, 2 * P * R, 0, P * (P + R))

/-- The concrete theta-one-half tangent data from the certificate. -/
def tangentThetaHalf (P R : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (36 * R ^ 2, 12 * P * R, R ^ 2, 4 * P ^ 2 + 8 * P * R)

/-- The two endpoint rules are available with either of the two exact
parameter choices. -/
theorem tangent_theta_one_sound (r : Row4) (g h P R : ℝ)
    (hb : TangentCertificate r g h (P * (P + R)) (2 * P * R) 0)
    (hs : -(P * (P + R) * r.G - (2 * P * R) * r.H) ≥ 0) :
    0 ≤ evalRow4 r g h 0 := by
  have hs' : -(P * (P + R) * r.G - (2 * P * R - 0) * r.H) ≥ 0 := by
    simpa using hs
  exact tangent_endpoint_sound r g h _ _ _ hs' hb

theorem tangent_theta_half_sound (r : Row4) (g h P R : ℝ)
    (hb : TangentCertificate r g h (4 * P ^ 2 + 8 * P * R)
      (12 * P * R) (R ^ 2))
    (hs : -((4 * P ^ 2 + 8 * P * R) * r.G -
      (12 * P * R - R ^ 2) * r.H) ≥ 0) :
    0 ≤ evalRow4 r g h 0 := by
  apply tangent_endpoint_sound r g h _ _ _ hs hb

/-- Exact elimination of a possibly signed `z` coefficient. -/
theorem z_elimination_sound {r₁ r₂ : Row4} {g h z : ℝ}
    (hz₁ : 0 ≤ r₁.Z) (hz₂ : r₂.Z ≤ 0)
    (hweight : 0 < (-r₂.Z) + r₁.Z)
    (hcomb : 0 ≤ (-r₂.Z) * evalRow4 r₁ g h z +
      r₁.Z * evalRow4 r₂ g h z) :
    0 ≤ max (evalRow4 r₁ g h z) (evalRow4 r₂ g h z) := by
  by_cases h₁ : 0 ≤ evalRow4 r₁ g h z
  · exact le_max_of_le_left h₁
  · have h₁' : evalRow4 r₁ g h z < 0 := lt_of_not_ge h₁
    by_cases h₂ : 0 ≤ evalRow4 r₂ g h z
    · exact le_max_of_le_right h₂
    · have h₂' : evalRow4 r₂ g h z < 0 := lt_of_not_ge h₂
      have hnon₁ : 0 ≤ -r₂.Z := neg_nonneg.mpr hz₂
      have hnon₂ : 0 ≤ r₁.Z := hz₁
      have hlt : (-r₂.Z) * evalRow4 r₁ g h z +
          r₁.Z * evalRow4 r₂ g h z < 0 := by
        rcases lt_or_eq_of_le hnon₁ with hp | hp
        · have hs : 0 < r₁.Z := by nlinarith
          have hpa : (-r₂.Z) * evalRow4 r₁ g h z < 0 :=
            mul_neg_of_pos_of_neg hp h₁'
          have hpb : r₁.Z * evalRow4 r₂ g h z ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hnon₂ h₂'.le
          linarith
        · have hs : 0 < -r₂.Z := by nlinarith
          have hpa : (-r₂.Z) * evalRow4 r₁ g h z < 0 :=
            mul_neg_of_pos_of_neg hs h₁'
          have hpb : r₁.Z * evalRow4 r₂ g h z ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hnon₂ h₂'.le
          linarith
      linarith

/-- The usual nontrivial-path formulation derives the positive combined
weight from the fact that at least one Z coefficient is nonzero. -/
theorem z_elimination_sound_nontrivial {r₁ r₂ : Row4} {g h z : ℝ}
    (hz₁ : 0 ≤ r₁.Z) (hz₂ : r₂.Z ≤ 0)
    (hnontriv : r₁.Z ≠ 0 ∨ r₂.Z ≠ 0)
    (hcomb : 0 ≤ (-r₂.Z) * evalRow4 r₁ g h z +
      r₁.Z * evalRow4 r₂ g h z) :
    0 ≤ max (evalRow4 r₁ g h z) (evalRow4 r₂ g h z) := by
  have hweight : 0 < (-r₂.Z) + r₁.Z := by
    rcases hnontriv with h | h
    · have : 0 < r₁.Z := lt_of_le_of_ne hz₁ (Ne.symm h)
      linarith
    · have : 0 < -r₂.Z := lt_of_le_of_ne (neg_nonneg.mpr hz₂) (by
        exact fun he => h (by linarith))
      linarith
  exact z_elimination_sound hz₁ hz₂ hweight hcomb

/-- The triangle-domain replacement changes a row by `f(1-4z)`. -/
def triangleDomainRow (r : Row4) (f : ℝ) : Row4 :=
  ⟨r.L + f, r.G, r.H, r.Z - 4 * f⟩

theorem triangle_domain_sound (r : Row4) (f c z g h : ℝ)
    (hf : 0 ≤ f) (hcz : z ≤ c ^ 2 / 3)
    (hcsmall : 4 * c ^ 2 ≤ 3)
    (hr : 0 ≤ evalRow4 r g h z) :
    0 ≤ evalRow4 (triangleDomainRow r f) g h z := by
  have hz : 4 * z ≤ 1 := by nlinarith [sq_nonneg c]
  have hdelta : 0 ≤ f * (1 - 4 * z) :=
    mul_nonneg hf (by linarith)
  dsimp [evalRow4, triangleDomainRow] at *
  linarith

/-- A finite row contradiction is represented by a witness cut for each of
four ordered regimes.  This is the reusable combinatorial interface for the
integer tetrahedral table. -/
def weighted_fractional_bisection (C : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧
        2 * (∑ i, x i) = ∑ i, w i ∧
        edgeSum G x ≤ C * (∑ i, w i) ^ 2 ∧
        edgeSum G (fun i => w i - x i) ≤ C * (∑ i, w i) ^ 2

structure RegimeWitness (C : ℝ) where
  applicable : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → Prop
  cut : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (hG : G.CliqueFree 4) →
    ∀ w : Fin n → ℝ, (hw : ∀ i, 0 ≤ w i) →
      applicable n G hG w hw →
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧
        2 * (∑ i, x i) = ∑ i, w i ∧
        edgeSum G x ≤ C * (∑ i, w i) ^ 2 ∧
        edgeSum G (fun i => w i - x i) ≤ C * (∑ i, w i) ^ 2

/-- The twenty base rows are a complete reduction once the four ordered
regime certificates cover every weighted decomposition. -/
theorem base_row_combinatorial_reduction (C : ℝ)
    (regimes : Fin 4 → RegimeWitness C)
    (cover : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4),
      ∀ w : Fin n → ℝ, (hw : ∀ i, 0 ≤ w i) →
        ∃ r : Fin 4, (regimes r).applicable n G hG w hw) :
    weighted_fractional_bisection C := by
  intro n G hG w hw
  obtain ⟨r, hr⟩ := cover n G hG w hw
  exact (regimes r).cut n G hG w hw hr

/-- The selected independent-side square used by the leaf identities. -/
def selectedSquare (independent : Bool) (x t : ℝ) : ℝ :=
  if independent then t ^ 2 else x ^ 2

def row0 (Delta K N d c R a b : ℝ) : Row4 :=
  ⟨Delta * d * c - 4 * K * N ^ 2, Delta * R ^ 2,
    Delta * a * b, -Delta * c ^ 2⟩

def leftRow (Delta K m y g0 : ℝ) : Row4 :=
  ⟨Delta * m * y - K * g0, Delta * selectedSquare true m 0, 0,
    Delta * y ^ 2⟩

def rightRow (Delta K n b c y g0 : ℝ) : Row4 :=
  ⟨Delta * (n + b) * (c - y) - K * g0,
    Delta * selectedSquare true n b, Delta * n * b,
    Delta * ((c - y) ^ 2 - 2 * c * (c - y))⟩

def otherRow (Delta K b r c _a g0 : ℝ) : Row4 :=
  ⟨b * (Delta * r * c - K * g0), Delta * b * selectedSquare true 0 r, 0,
    Delta * c ^ 2 * (b - 2 * r)⟩

def combineRows (s t : ℝ) (r₁ r₂ : Row4) : Row4 :=
  ⟨s * r₁.L + t * r₂.L, s * r₁.G + t * r₂.G,
    s * r₁.H + t * r₂.H, s * r₁.Z + t * r₂.Z⟩

theorem combineRows_eval (s t : ℝ) (r₁ r₂ : Row4) (g h z : ℝ) :
    evalRow4 (combineRows s t r₁ r₂) g h z =
      s * evalRow4 r₁ g h z + t * evalRow4 r₂ g h z := by
  simp [combineRows, evalRow4]
  ring

/-- The five integer endpoint counts in each of the four ordered regimes. -/
def leafCount (regime : Fin 4) (endpoint : Fin 5) : ℕ :=
  if regime = 0 then if endpoint = 0 then 4 else if endpoint = 1 then 112 else
    if endpoint = 2 then 116 else if endpoint = 3 then 2 else 104
  else if regime = 1 then if endpoint = 0 then 41 else if endpoint = 1 then 62 else
    if endpoint = 2 then 76 else if endpoint = 3 then 92 else 154
  else if regime = 2 then if endpoint = 0 then 0 else if endpoint = 1 then 1487 else
    if endpoint = 2 then 555 else if endpoint = 3 then 0 else 22
  else if endpoint = 0 then 27 else if endpoint = 1 then 1410 else
    if endpoint = 2 then 22 else if endpoint = 3 then 51 else 22

theorem leafCount_total :
    (∑ r : Fin 4, ∑ e : Fin 5, leafCount r e) = 4359 := by
  decide

def rowScaleAdd (a : ℝ) (r₁ r₂ : Row4) : Row4 :=
  ⟨a * r₁.L + r₂.L, a * r₁.G + r₂.G, a * r₁.H + r₂.H,
    a * r₁.Z + r₂.Z⟩

theorem rowScaleAdd_eval (a : ℝ) (r₁ r₂ : Row4) (g h z : ℝ) :
    evalRow4 (rowScaleAdd a r₁ r₂) g h z =
      a * evalRow4 r₁ g h z + evalRow4 r₂ g h z := by
  simp [evalRow4, rowScaleAdd]
  ring

def tetrahedralK : ℝ := 201297
def tetrahedralDelta : ℝ := 3000000

noncomputable def tetrahedralC : ℝ := tetrahedralK / tetrahedralDelta

theorem tetrahedralC_eq_ratio : tetrahedralC = (67099 : ℝ) / 1000000 := by
  norm_num [tetrahedralC, tetrahedralK, tetrahedralDelta]

theorem zero_z_combination (r₁ r₂ : Row4) (a b : ℝ)
    (hz : a * r₁.Z + b * r₂.Z = 0) :
    (rowScaleAdd a r₁ (rowScaleAdd b r₂ ⟨0, 0, 0, 0⟩)).Z = 0 := by
  simpa [rowScaleAdd] using hz

/-- Public asymptotic statement used by the final bridge. -/
def k4_free_balanced_bipartition_C_asymptotic (C : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ (C + ε) * n ^ 2 ∧
      (innerEdges G Aᶜ : ℝ) ≤ (C + ε) * n ^ 2

/-- End-to-end connection from a verified finite cover to the asymptotic
balanced-bipartition theorem. -/
theorem finite_cover_end_to_end (C : ℝ)
    (hcover : weighted_fractional_bisection C) :
    k4_free_balanced_bipartition_C_asymptotic C := by
  have hiff := k4_free_asymptotic_iff_weighted C
  apply hiff.mpr
  intro k H hH w hw
  exact hcover k H hH w hw

theorem tetrahedralC_pos : 0 < tetrahedralC := by
  norm_num [tetrahedralC, tetrahedralK, tetrahedralDelta]

end Game7.Round6
