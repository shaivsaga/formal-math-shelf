import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt


set_option autoImplicit false

namespace Arxiv.«2603.22010»

abbrev Point3 := Fin 3 → ℝ

noncomputable def tourSum (k : ℕ) {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i : Fin n, (√(∑ j, (x i j - x (finRotate n i) j) ^ 2)) ^ k

lemma tourSum_nonneg (k n : ℕ) (x : Fin n → Fin k → ℝ) : 0 ≤ tourSum k x := by
  unfold tourSum
  exact Finset.sum_nonneg fun i _ => by positivity

end Arxiv.«2603.22010»


namespace Arxiv.«2603.22010»

/-- The powered Euclidean cost of one directed edge. -/
noncomputable def edgeCost (k : ℕ) {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  (√(∑ j, (u j - v j) ^ 2)) ^ k

lemma edgeCost_nonneg (k : ℕ) {d : ℕ} (u v : Fin d → ℝ) : 0 ≤ edgeCost k u v := by
  unfold edgeCost
  positivity

/-- Concatenation of the two indexed vertex lists. -/
def tourSplice {m n k : ℕ} (x : Fin m → Fin k → ℝ) (y : Fin n → Fin k → ℝ) :
    Fin (m + n) → Fin k → ℝ := Fin.addCases x y

/-- Cut-and-join inequality in its additive form.  A concrete concatenation of two
closed tours supplies `hdecomp` by splitting the finite sum at the cut. -/
lemma tourSum_splice (k m n : ℕ) (x : Fin m → Fin k → ℝ) (y : Fin n → Fin k → ℝ)
    (x₀ xₗ : Fin m) (y₀ yₗ : Fin n)
    (hdecomp : tourSum k (tourSplice x y) = tourSum k x + tourSum k y
      - edgeCost k (x xₗ) (x x₀) - edgeCost k (y yₗ) (y y₀)
      + edgeCost k (x xₗ) (y y₀) + edgeCost k (y yₗ) (x x₀)) :
    tourSum k (tourSplice x y) ≤ tourSum k x + tourSum k y
      + edgeCost k (x xₗ) (y y₀) + edgeCost k (y yₗ) (x x₀) := by
  rw [hdecomp]
  have hx := edgeCost_nonneg k (x xₗ) (x x₀)
  have hy := edgeCost_nonneg k (y yₗ) (y y₀)
  linarith

end Arxiv.«2603.22010»

namespace Arxiv.«2603.22010»

/-- The cubed distance to a fixed point is convex, the structural fact behind
vertex reduction for a fixed tour. -/
lemma dist_cube_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) : ConvexOn ℝ Set.univ (fun z : E => (dist z u) ^ 3) := by
  exact (convexOn_univ_dist u).pow (fun _ _ => dist_nonneg) 3

lemma tourSum_zero (k : ℕ) (x : Fin 0 → Fin k → ℝ) : tourSum k x = 0 := by
  simp [tourSum]

lemma tourSum_one (k : ℕ) (hk : 0 < k) (x : Fin 1 → Fin k → ℝ) : tourSum k x = 0 := by
  simp [tourSum, finRotate_one, hk.ne' ]

lemma tourSum_one_exact (k : ℕ) (x : Fin 1 → Fin k → ℝ) :
    tourSum k x = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [tourSum, finRotate_one]
  · simp [tourSum, finRotate_one, hk]

lemma tourSum_two (k : ℕ) (x : Fin 2 → Fin k → ℝ) :
    tourSum k x = 2 * (√(∑ j, (x 0 j - x 1 j) ^ 2)) ^ k := by
  simp [tourSum, Fin.sum_univ_succ, finRotate_apply]
  have hsum : (∑ j, (x 1 j - x 0 j) ^ 2) = ∑ j, (x 0 j - x 1 j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum]
  ring

lemma tourSum_three (k : ℕ) (x : Fin 3 → Fin k → ℝ) :
    tourSum k x =
      (√(∑ j, (x 0 j - x 1 j) ^ 2)) ^ k +
      (√(∑ j, (x 1 j - x 2 j) ^ 2)) ^ k +
      (√(∑ j, (x 2 j - x 0 j) ^ 2)) ^ k := by
  simp [tourSum, Fin.sum_univ_succ, finRotate_apply]
  ring

lemma tourSum_four (k : ℕ) (x : Fin 4 → Fin k → ℝ) :
    tourSum k x =
      (√(∑ j, (x 0 j - x 1 j) ^ 2)) ^ k +
      (√(∑ j, (x 1 j - x 2 j) ^ 2)) ^ k +
      (√(∑ j, (x 2 j - x 3 j) ^ 2)) ^ k +
      (√(∑ j, (x 3 j - x 0 j) ^ 2)) ^ k := by
  simp [tourSum, Fin.sum_univ_succ, finRotate_apply]
  ring

end Arxiv.«2603.22010»

namespace Arxiv.«2603.22010»

lemma pair_sq_diff_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : (a - b) ^ 2 ≤ 1 := by
  have hleft : -1 ≤ a - b := by linarith
  have hright : a - b ≤ 1 := by linarith
  have h1 : 0 ≤ 1 - (a - b) := by linarith
  have h2 : 0 ≤ 1 + (a - b) := by linarith
  nlinarith [mul_nonneg h1 h2]

lemma sorted_sq_diff_le_two {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hca : c - a ≤ 1) :
    (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≤ 2 := by
  have hp : 0 ≤ b - a := sub_nonneg.mpr hab
  have hq : 0 ≤ c - b := sub_nonneg.mpr hbc
  have hsum0 : 0 ≤ c - a := by linarith
  have hleft : 0 ≤ 1 - (c - a) := by linarith
  have hright : 0 ≤ 1 + (c - a) := by linarith
  have hsq : (c - a) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hleft hright]
  nlinarith [mul_nonneg hp hq]

lemma three_sq_diff_le_two {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≤ 2 := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact sorted_sq_diff_le_two hab hbc (by linarith)
    · rcases le_total a c with hac | hca
      · nlinarith [sorted_sq_diff_le_two hac hcb (by linarith)]
      · nlinarith [sorted_sq_diff_le_two hca hab (by linarith)]
  · rcases le_total b c with hbc | hcb
    · rcases le_total a c with hac | hca
      · nlinarith [sorted_sq_diff_le_two hba hac (by linarith)]
      · nlinarith [sorted_sq_diff_le_two hbc hca (by linarith)]
    · nlinarith [sorted_sq_diff_le_two (a := c) (b := b) (c := a) hcb hba (by linarith)]

lemma cube_sum_bound {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha3 : a ≤ 3) (hb3 : b ≤ 3) (hc3 : c ≤ 3) (hs : a + b + c ≤ 6) :
    (√a) ^ 3 + (√b) ^ 3 + (√c) ^ 3 ≤ 8 * √2 := by
  have hsa : √a ≤ √3 := Real.sqrt_le_sqrt ha3
  have hsb : √b ≤ √3 := Real.sqrt_le_sqrt hb3
  have hsc : √c ≤ √3 := Real.sqrt_le_sqrt hc3
  have hsqA : (√a) ^ 2 = a := Real.sq_sqrt ha0
  have hsqB : (√b) ^ 2 = b := Real.sq_sqrt hb0
  have hsqC : (√c) ^ 2 = c := Real.sq_sqrt hc0
  have hca : (√a) ^ 3 ≤ a * √3 := by
    calc
      (√a) ^ 3 = a * √a := by rw [show (√a) ^ 3 = (√a) ^ 2 * √a by ring, hsqA]
      _ ≤ a * √3 := mul_le_mul_of_nonneg_left hsa ha0
  have hcb : (√b) ^ 3 ≤ b * √3 := by
    calc
      (√b) ^ 3 = b * √b := by rw [show (√b) ^ 3 = (√b) ^ 2 * √b by ring, hsqB]
      _ ≤ b * √3 := mul_le_mul_of_nonneg_left hsb hb0
  have hcc : (√c) ^ 3 ≤ c * √3 := by
    calc
      (√c) ^ 3 = c * √c := by rw [show (√c) ^ 3 = (√c) ^ 2 * √c by ring, hsqC]
      _ ≤ c * √3 := mul_le_mul_of_nonneg_left hsc hc0
  have hsum : (√a) ^ 3 + (√b) ^ 3 + (√c) ^ 3 ≤ (a + b + c) * √3 := by
    nlinarith [hca, hcb, hcc]
  have hmul : (a + b + c) * √3 ≤ 6 * √3 :=
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  have hconst : (6 : ℝ) * √3 ≤ 8 * √2 := by
    have h2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sqrt_nonneg (3 : ℝ)]
  exact hsum.trans (hmul.trans hconst)

lemma edge_sq_nonneg {n : ℕ} (x : Fin n → Fin 3 → ℝ) (a b : Fin n) :
    0 ≤ ∑ j, (x a j - x b j) ^ 2 := by positivity

lemma edge_sq_le_three {n : ℕ} (x : Fin n → Fin 3 → ℝ)
    (hx : ∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1) (a b : Fin n) :
    ∑ j, (x a j - x b j) ^ 2 ≤ 3 := by
  have hj : ∀ j : Fin 3, (x a j - x b j) ^ 2 ≤ 1 := by
    intro j
    exact pair_sq_diff_le_one (hx a j).1 (hx a j).2 (hx b j).1 (hx b j).2
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  simp at hs
  exact hs

lemma three_edges_sq_le_six (x : Fin 3 → Fin 3 → ℝ)
    (hx : ∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1) :
    (∑ j, (x 0 j - x 1 j) ^ 2) +
      (∑ j, (x 1 j - x 2 j) ^ 2) +
      (∑ j, (x 2 j - x 0 j) ^ 2) ≤ 6 := by
  have hj : ∀ j : Fin 3,
      (x 0 j - x 1 j) ^ 2 + (x 1 j - x 2 j) ^ 2 + (x 2 j - x 0 j) ^ 2 ≤ 2 := by
    intro j
    exact three_sq_diff_le_two (hx 0 j).1 (hx 0 j).2 (hx 1 j).1 (hx 1 j).2
      (hx 2 j).1 (hx 2 j).2
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  norm_num at hs ⊢
  simpa [Finset.sum_add_distrib, add_assoc, add_left_comm, add_comm] using hs

end Arxiv.«2603.22010»

namespace Arxiv.«2603.22010»

lemma two_cube_bound {a : ℝ} (ha0 : 0 ≤ a) (ha3 : a ≤ 3) :
    2 * (√a) ^ 3 ≤ 8 * √2 := by
  have h := cube_sum_bound (a := a) (b := a) (c := 0) ha0 ha0 (by norm_num) ha3 ha3 (by norm_num) (by linarith)
  norm_num at h
  nlinarith [h]

lemma bollobas_meir_three_of_card_le_three (X : Finset Point3)
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hcard : X.card ≤ 3) :
    ∃ σ : Fin X.card ≃ X, tourSum 3 (fun i => (σ i).1) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) := by
  let σ : Fin X.card ≃ X := (Finset.equivFin X).symm
  have hcases : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0] at σ ⊢
    refine ⟨σ, ?_⟩
    simp [tourSum]
    positivity
  · rw [h1] at σ ⊢
    refine ⟨σ, ?_⟩
    have h := tourSum_one 3 (by norm_num) (fun i => (σ i).1)
    rw [h]
    positivity
  · rw [h2] at σ ⊢
    refine ⟨σ, ?_⟩
    let x : Fin 2 → Fin 3 → ℝ := fun i => (σ i).1
    have hx : ∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1 := by
      intro i j
      exact hX (σ i).1 (σ i).2 j
    have ha0 : 0 ≤ ∑ j, (x 0 j - x 1 j) ^ 2 := edge_sq_nonneg x 0 1
    have ha3 : ∑ j, (x 0 j - x 1 j) ^ 2 ≤ 3 := edge_sq_le_three x hx 0 1
    have hb := two_cube_bound ha0 ha3
    rw [tourSum_two]
    have hpow : (2 : ℝ) ^ ((7 : ℝ) / 2) = 8 * √2 := by
      rw [Real.rpow_div_two_eq_sqrt (r := (7 : ℝ)) (by norm_num)]
      have hseven : (7 : ℝ) = (7 : ℕ) := by norm_num
      rw [hseven, Real.rpow_natCast]
      have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [show (√(2 : ℝ)) ^ 7 = ((√(2 : ℝ)) ^ 2) ^ 3 * √2 by ring, hs]
      norm_num
    rw [hpow]
    exact hb
  · rw [h3] at σ ⊢
    refine ⟨σ, ?_⟩
    let x : Fin 3 → Fin 3 → ℝ := fun i => (σ i).1
    have hx : ∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1 := by
      intro i j
      exact hX (σ i).1 (σ i).2 j
    have ha0 : 0 ≤ ∑ j, (x 0 j - x 1 j) ^ 2 := edge_sq_nonneg x 0 1
    have hb0 : 0 ≤ ∑ j, (x 1 j - x 2 j) ^ 2 := edge_sq_nonneg x 1 2
    have hc0 : 0 ≤ ∑ j, (x 2 j - x 0 j) ^ 2 := edge_sq_nonneg x 2 0
    have ha3 : ∑ j, (x 0 j - x 1 j) ^ 2 ≤ 3 := edge_sq_le_three x hx 0 1
    have hb3 : ∑ j, (x 1 j - x 2 j) ^ 2 ≤ 3 := edge_sq_le_three x hx 1 2
    have hc3 : ∑ j, (x 2 j - x 0 j) ^ 2 ≤ 3 := edge_sq_le_three x hx 2 0
    have hs := three_edges_sq_le_six x hx
    have hb := cube_sum_bound ha0 hb0 hc0 ha3 hb3 hc3 hs
    rw [tourSum_three]
    have hpow : (2 : ℝ) ^ ((7 : ℝ) / 2) = 8 * √2 := by
      rw [Real.rpow_div_two_eq_sqrt (r := (7 : ℝ)) (by norm_num)]
      have hseven : (7 : ℝ) = (7 : ℕ) := by norm_num
      rw [hseven, Real.rpow_natCast]
      have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [show (√(2 : ℝ)) ^ 7 = ((√(2 : ℝ)) ^ 2) ^ 3 * √2 by ring, hs]
      norm_num
    rw [hpow]
    exact hb

end Arxiv.«2603.22010»

namespace Arxiv.«2603.22010»

lemma bollobas_meir_three_of_card_le_four_of_card_ne_four
    (X : Finset Point3)
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hcard : X.card ≤ 4) (hne : X.card ≠ 4) :
    ∃ σ : Fin X.card ≃ X, tourSum 3 (fun i => (σ i).1) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) := by
  apply bollobas_meir_three_of_card_le_three X hX
  omega

lemma tourSum_rotate (k n : ℕ) (x : Fin n → Fin k → ℝ) :
    tourSum k (x ∘ finRotate n) = tourSum k x := by
  unfold tourSum
  simpa only [Function.comp_apply] using
    (Equiv.sum_comp (finRotate n)
      (fun i => (√(∑ j, (x i j - x (finRotate n i) j) ^ 2)) ^ k))

lemma tourSum_reflect_index (k n : ℕ) (x : Fin n → Fin k → ℝ)
    (r : Equiv.Perm (Fin n))
    (hr : ∀ i, finRotate n (r (finRotate n i)) = r i) :
    tourSum k (x ∘ r) = tourSum k x := by
  unfold tourSum
  apply Fintype.sum_equiv ((finRotate n).trans r)
  intro i
  simp only [Function.comp_apply, Equiv.trans_apply, hr]
  change (√(∑ j, (x (r i) j - x (r (finRotate n i)) j) ^ 2)) ^ k = _
  rw [show (∑ j, (x (r i) j - x (r (finRotate n i)) j) ^ 2) =
      ∑ j, (x (r (finRotate n i)) j - x (r i) j) ^ 2 by
    apply Finset.sum_congr rfl
    intro j hj
    ring]

lemma tourSum_reverse (k n : ℕ) (x : Fin n → Fin k → ℝ) :
    tourSum k (x ∘ Fin.rev) = tourSum k x := by
  refine tourSum_reflect_index k n x Fin.revPerm ?_
  intro i
  have := i.neZero
  simp only [finRotate_apply, Fin.revPerm_apply, Fin.rev_add, sub_add_cancel]

lemma tourSum_coord_perm (k n : ℕ) (x : Fin n → Fin k → ℝ)
    (p : Equiv.Perm (Fin k)) :
    tourSum k (fun i j => x i (p j)) = tourSum k x := by
  unfold tourSum
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun z : ℝ => z ^ k)
  congr 1
  simpa only [Function.comp_apply] using
    (Equiv.sum_comp p (fun j => (x i j - x (finRotate n i) j) ^ 2))

lemma tourSum_coord_reflect (k n : ℕ) (x : Fin n → Fin k → ℝ)
    (s : Fin k → Bool) :
    tourSum k (fun i j => if s j then 1 - x i j else x i j) = tourSum k x := by
  unfold tourSum
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun z : ℝ => z ^ k)
  apply congrArg (fun z : ℝ => √z)
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : s j
  · simp [h]
    ring
  · simp [h]

lemma tourSum_affine (k n : ℕ) (t : ℝ) (c : Fin k → ℝ)
    (x : Fin n → Fin k → ℝ) (ht : 0 ≤ t) :
    tourSum k (fun i j => t * x i j + c j) = t ^ k * tourSum k x := by
  unfold tourSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hsq : ∀ j : Fin k,
      (t * x i j + c j - (t * x (finRotate n i) j + c j)) ^ 2 =
        t ^ 2 * (x i j - x (finRotate n i) j) ^ 2 := by
    intro j
    ring
  simp_rw [hsq]
  rw [← Finset.mul_sum]
  have hroot : √(t ^ 2 * ∑ j, (x i j - x (finRotate n i) j) ^ 2) =
      t * √(∑ j, (x i j - x (finRotate n i) j) ^ 2) := by
    rw [show t ^ 2 * (∑ j, (x i j - x (finRotate n i) j) ^ 2) =
        (t * t) * (∑ j, (x i j - x (finRotate n i) j) ^ 2) by ring]
    rw [Real.sqrt_mul (mul_nonneg ht ht), Real.sqrt_mul_self ht]
  rw [hroot]
  ring

end Arxiv.«2603.22010»

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Arxiv.«2603.22010»

/-- AM–GM with equality at squared distance two. -/
private lemma bm_cubic_majorant {u : ℝ} (hu : 0 ≤ u) :
    2 * √2 * (√u) ^ 3 ≤ u ^ 2 + 2 * u := by
  have ht : 2 * √2 * √u ≤ u + 2 := by
    linarith only [sq_nonneg (√u - √2), Real.sq_sqrt hu,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [pow_succ (√u) 2, Real.sq_sqrt hu]
  linarith only [mul_le_mul_of_nonneg_left ht hu]

/-- If the third side is longest, the two other cubed lengths sum to at most
(4\sqrt 2). Here all three variables are squared lengths. -/
lemma bm_two_sides {u v m : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hum : u ≤ m) (hvm : v ≤ m) (hs : u + v + m ≤ 6) :
    (√u) ^ 3 + (√v) ^ 3 ≤ 4 * √2 := by
  have hq : u ^ 2 + 2 * u + (v ^ 2 + 2 * v) ≤ 16 := by
    rcases le_total u 2 with hu2 | hu2
    · rcases le_total v 2 with hv2 | hv2
      · linarith only [hu2, hv2, mul_nonneg hu (sub_nonneg.mpr hu2),
          mul_nonneg hv (sub_nonneg.mpr hv2)]
      · have hv3 : v ≤ 3 := by linarith
        linarith only [hvm, hs, hv2, mul_nonneg hu (sub_nonneg.mpr hu2),
          mul_nonneg (sub_nonneg.mpr hv2) (sub_nonneg.mpr hv3)]
    · have hu3 : u ≤ 3 := by linarith
      have hv2 : v ≤ 2 := by linarith
      linarith only [hum, hs, hu2, mul_nonneg hv (sub_nonneg.mpr hv2),
        mul_nonneg (sub_nonneg.mpr hu2) (sub_nonneg.mpr hu3)]
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) * √2 by positivity)
  linarith only [bm_cubic_majorant hu, bm_cubic_majorant hv, hq,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private noncomputable def bm_sq (a b : Fin 3 → ℝ) : ℝ := ∑ j, (a j - b j) ^ 2

private lemma bm_sq_comm (a b : Fin 3 → ℝ) : bm_sq a b = bm_sq b a := by
  unfold bm_sq
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Put a longest edge on the diagonal. Each of the two paths around it
is bounded by the same three-point inequality. -/
theorem bollobas_meir_three_of_card_le_four (X : Finset Point3)
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hcard : X.card ≤ 4) :
    ∃ σ : Fin X.card ≃ X, tourSum 3 (fun i => (σ i).1) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) := by
  classical
  by_cases h4 : X.card = 4
  swap
  · exact bollobas_meir_three_of_card_le_four_of_card_ne_four X hX hcard h4
  let σ₀ : Fin X.card ≃ X := (Finset.equivFin X).symm
  rw [h4] at σ₀ ⊢
  let diag : (Fin 4 ≃ X) → ℝ := fun τ => bm_sq (τ 0).1 (τ 2).1
  obtain ⟨σ, _, hm⟩ := Finset.exists_max_image Finset.univ diag ⟨σ₀, Finset.mem_univ _⟩
  refine ⟨σ, ?_⟩
  let x : Fin 4 → Fin 3 → ℝ := fun i => (σ i).1
  have hx (i : Fin 4) (j : Fin 3) := hX (σ i).1 (σ i).2 j
  have path (i : Fin 4) (hi : i ≠ 0) (hi' : i ≠ 2) :
      (√(bm_sq (x 0) (x i))) ^ 3 + (√(bm_sq (x i) (x 2))) ^ 3 ≤ 4 * √2 := by
    apply bm_two_sides (m := diag σ) (edge_sq_nonneg x 0 i) (edge_sq_nonneg x i 2)
    · simpa [diag, bm_sq, x, Equiv.swap_apply_def, Ne.symm hi] using
        hm ((Equiv.swap 2 i).trans σ) (Finset.mem_univ _)
    · simpa [diag, bm_sq, x, Equiv.swap_apply_def, Ne.symm hi'] using
        hm ((Equiv.swap 0 i).trans σ) (Finset.mem_univ _)
    · change bm_sq (x 0) (x i) + bm_sq (x i) (x 2) + bm_sq (x 0) (x 2) ≤ 6
      rw [bm_sq_comm (x 0) (x 2)]
      have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        three_sq_diff_le_two (hx 0 j).1 (hx 0 j).2 (hx i j).1 (hx i j).2
          (hx 2 j).1 (hx 2 j).2
      calc
        bm_sq (x 0) (x i) + bm_sq (x i) (x 2) + bm_sq (x 2) (x 0) =
            ∑ j, ((x 0 j - x i j) ^ 2 + (x i j - x 2 j) ^ 2 +
              (x 2 j - x 0 j) ^ 2) := by
          simp only [bm_sq, Finset.sum_add_distrib]
        _ ≤ ∑ _ : Fin 3, (2 : ℝ) := h
        _ = 6 := by norm_num
  have hpow : (2 : ℝ) ^ ((7 : ℝ) / 2) = 8 * √2 := by
    rw [Real.rpow_div_two_eq_sqrt (r := (7 : ℝ)) (by norm_num),
      show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
    rw [show (√(2 : ℝ)) ^ 7 = ((√(2 : ℝ)) ^ 2) ^ 3 * √2 by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [tourSum_four, hpow]
  have h₁ := path 1 (by decide) (by decide)
  have h₃ := path 3 (by decide) (by decide)
  rw [bm_sq_comm (x 0) (x 3), bm_sq_comm (x 3) (x 2)] at h₃
  change (√(bm_sq (x 0) (x 1))) ^ 3 + (√(bm_sq (x 1) (x 2))) ^ 3 +
    (√(bm_sq (x 2) (x 3))) ^ 3 + (√(bm_sq (x 3) (x 0))) ^ 3 ≤ 8 * √2
  linarith only [h₁, h₃]

end Arxiv.«2603.22010»

