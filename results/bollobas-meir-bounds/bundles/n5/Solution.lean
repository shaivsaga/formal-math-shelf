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
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose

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

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace Arxiv.«2603.22010».Five

abbrev Label := Fin 5
abbrev Slot := Fin 4
abbrev Dim := Fin 3
abbrev Row := Label → ℕ
abbrev Axis := Slot → Row
abbrev Box := Dim → Axis
abbrev Rank := Label → Label
abbrev Vec := Label → ℝ
abbrev Cloud := Dim → Vec

def digit (n : ℕ) (i : Label) : Label := ⟨n / 5 ^ i.val % 5, Nat.mod_lt _ (by decide)⟩
def rootAxis (r : Rank) : Axis := fun k a => if (r a).val ≤ k.val then 2 else 0
def rootBox (y z : Rank) : Box := ![rootAxis id, rootAxis y, rootAxis z]
def d2 (a b : ℕ) := a*a + b*b - 2*a*b
def edge (x y z : Row) (a b : Label) : ℕ :=
  let u := d2 (x a) (x b) + d2 (y a) (y b) + d2 (z a) (z b)
  u * (u + 8)
def cycle (x y z : Row) (p : Rank) : ℕ :=
  edge x y z (p 0) (p 1) + edge x y z (p 1) (p 2) + edge x y z (p 2) (p 3) +
  edge x y z (p 3) (p 4) + edge x y z (p 4) (p 0)
def every4 (f : Slot → Bool) := f 0 && f 1 && f 2 && f 3
def every5 (f : Label → Bool) := f 0 && f 1 && f 2 && f 3 && f 4
def valid (p : Rank) : Bool := every5 fun a => every5 fun b => (p a != p b || a == b)
def leafOK (B : Box) (l : List Rank) : Bool :=
  !l.isEmpty && l.all valid &&
  every4 fun i => every4 fun j => every4 fun k =>
    decide ((l.map (cycle (B 0 i) (B 1 j) (B 2 k))).sum ≤ 512 * l.length)
def half (A : Axis) (i j : Slot) : Row := fun a => (A i a + A j a) / 2
def replace (B : Box) (d : Dim) (i j : Slot) : Box :=
  Function.update B d (Function.update (B d) i (half (B d) i j))
inductive Tree where
  | tip (l : List Rank)
  | cut (d : Dim) (i j : Slot) (l r : Tree)
def test (B : Box) : Tree → Bool
  | .tip l => leafOK B l
  | .cut d i j l r =>
    i != j && every5 (fun a => 2 * half (B d) i j a == B d i a + B d j a) &&
    test (replace B d i j) l && test (replace B d j i) r
def check (t : ℕ × ℕ × Tree) := test (rootBox (digit t.1) (digit t.2.1)) t.2.2
end Arxiv.«2603.22010».Five

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Arxiv.«2603.22010».Five
noncomputable section

def realRow (r : Row) : Vec := fun a => (r a : ℝ)
def Inside (A : Axis) (x : Vec) : Prop :=
  ∃ w : Slot → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∑ i, w i • realRow (A i)) = x

lemma splitAux (A : Axis) (i j : Slot) (hij : i ≠ j)
    (he : ∀ a, 2 * half A i j a = A i a + A j a)
    (w : Slot → ℝ) (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hle : w i ≤ w j) :
    Inside (Function.update A i (half A i j)) (∑ k, w k • realRow (A k)) := by
  let v := fun k => w k + (if k = i then w i else 0) - (if k = j then w i else 0)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro k
    by_cases h : k = j
    · subst k
      simp [v, Ne.symm hij, hle]
    · simp only [v, ite_eq_right h, sub_zero]
      exact add_nonneg (hw _) (by split <;> simp [hw])
  · simp [v, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]
  · funext a
    have hem : 2 * (half A i j a : ℝ) = (A i a : ℝ) + A j a := by
      exact_mod_cast he a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realRow]
    have hterm (k : Slot) :
        v k * ((Function.update A i (half A i j) k a : ℕ) : ℝ) =
        w k * (A k a : ℝ) + (if k = i then w i * A j a else 0) -
        (if k = j then w i * A j a else 0) := by
      by_cases h : k = i
      · subst k
        simp only [v, ite_eq_left, ite_eq_right hij, Function.update_self, sub_zero]
        linarith only [congrArg (fun z : ℝ => w i * z) hem]
      · rw [Function.update_of_ne h]
        by_cases g : k = j
        · subst k
          simp [v, Ne.symm hij]
          ring
        · simp [v,h,g]
    simp_rw [hterm]
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma splitBox (B : Box) (x : Cloud) (d : Dim) (i j : Slot) (hij : i ≠ j)
    (he : ∀ a, 2 * half (B d) i j a = B d i a + B d j a)
    (hx : ∀ e, Inside (B e) (x e)) :
    (∀ e, Inside (replace B d i j e) (x e)) ∨
    (∀ e, Inside (replace B d j i e) (x e)) := by
  obtain ⟨w,hw,hs,hm⟩ := hx d
  rcases le_total (w i) (w j) with h | h
  · left
    intro e
    by_cases g : e = d
    · subst e
      rw [replace, Function.update_self, ← hm]
      exact splitAux _ _ _ hij he w hw hs h
    · simpa [replace,g] using hx e
  · right
    intro e
    by_cases g : e = d
    · subst e
      rw [replace, Function.update_self, ← hm]
      apply splitAux _ _ _ (Ne.symm hij) _ w hw hs h
      intro a
      simpa [half, Nat.add_comm] using he a
    · simpa [replace,g] using hx e

def dist2 (a b : Label) (x : Cloud) : ℝ := ∑ d, (x d a - x d b)^2
def price (a b : Label) (x : Cloud) : ℝ := dist2 a b x ^ 2 + 8 * dist2 a b x
def cost (p : Rank) (x : Cloud) : ℝ :=
  price (p 0) (p 1) x + price (p 1) (p 2) x + price (p 2) (p 3) x +
  price (p 3) (p 4) x + price (p 4) (p 0) x
def total (l : List Rank) (x : Cloud) : ℝ := (l.map (fun p => cost p x)).sum

lemma priceConvex (a b : Label) : ConvexOn ℝ Set.univ (price a b) := by
  have hd : ConvexOn ℝ Set.univ (dist2 a b) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht hst
    simp only [dist2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    have hn := mul_nonneg (mul_nonneg hs ht)
      (sq_nonneg ((x d a - x d b) - (y d a - y d b)))
    rw [show t = 1 - s by linarith] at hn ⊢
    linarith only [hn]
  exact (hd.pow (fun x _ => by unfold dist2; positivity) 2).add
    (hd.smul (show (0 : ℝ) ≤ 8 by norm_num))

lemma totalConvex (l : List Rank) : ConvexOn ℝ Set.univ (total l) := by
  induction l with
  | nil => exact (convexOn_const (c := (0 : ℝ)) (convex_univ (𝕜 := ℝ) (E := Cloud)))
  | cons p l ih =>
    have hc : ConvexOn ℝ Set.univ (cost p) :=
      ((((priceConvex _ _).add (priceConvex _ _)).add
        (priceConvex _ _)).add (priceConvex _ _)).add (priceConvex _ _)
    rw [show total (p :: l) = cost p + total l by funext x; simp [total]]
    exact hc.add ih

lemma liftAxis (f : Cloud → ℝ) (hf : ConvexOn ℝ Set.univ f) (c : ℝ)
    (A : Axis) (x : Cloud) (d : Dim) (hx : Inside A (x d))
    (h : ∀ k, f (Function.update x d (realRow (A k))) ≤ c) : f x ≤ c := by
  obtain ⟨w,hw,hs,hm⟩ := hx
  let v := fun k => Function.update x d (realRow (A k))
  have hx' : (∑ k, w k • v k) = x := by
    funext e
    by_cases g : e = d
    · subst e
      simpa [v, Finset.sum_apply] using hm
    · simp only [Finset.sum_apply, Pi.smul_apply, v, Function.update_of_ne g]
      rw [← Finset.sum_smul, hs, one_smul]
  calc
    f x = f (∑ k, w k • v k) := congrArg f hx'.symm
    _ ≤ ∑ k, w k • f (v k) := hf.map_sum_le (fun k _ => hw k) hs (fun _ _ => Set.mem_univ _)
    _ ≤ ∑ k, w k * c := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hw k)
    _ = c := by rw [← Finset.sum_mul, hs, one_mul]

end
end Arxiv.«2603.22010».Five

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Arxiv.«2603.22010».Five
noncomputable section
lemma every4_true {f : Slot → Bool} (h : every4 f = true) (i : Slot) : f i = true := by
  simp only [every4, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
lemma every5_true {f : Label → Bool} (h : every5 f = true) (i : Label) : f i = true := by
  simp only [every5, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

lemma valid_inj {p : Rank} (h : valid p = true) : Function.Injective p := by
  intro a b hab
  have ht := every5_true (every5_true h a) b
  simpa [hab] using ht
lemma d2_cast (a b : ℕ) : (d2 a b : ℝ) = ((a : ℝ) - b)^2 := by
  have hh : 2*a*b ≤ a*a + b*b := by
    have hi : 2*(a : ℤ)*b ≤ (a : ℤ)*a + (b : ℤ)*b := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast hi
  rw [d2, Nat.cast_sub hh]
  push_cast
  ring
lemma edge_cast (x y z : Row) (a b : Label) :
    (edge x y z a b : ℝ) = price a b ![realRow x, realRow y, realRow z] := by
  simp [edge, price, dist2, Fin.sum_univ_three, realRow, d2_cast]
  ring
lemma cycle_cast (x y z : Row) (p : Rank) :
    (cycle x y z p : ℝ) = cost p ![realRow x, realRow y, realRow z] := by
  simp only [cycle, cost, Nat.cast_add, edge_cast]
lemma total_cast (x y z : Row) (l : List Rank) :
    ((l.map (cycle x y z)).sum : ℝ) = total l ![realRow x, realRow y, realRow z] := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, cycle_cast, ih]
    simp [total]

lemma leaf_bound (B : Box) (l : List Rank) (x : Cloud) (hx : ∀ d, Inside (B d) (x d))
    (hl : leafOK B l = true) : total l x ≤ 512 * (l.length : ℝ) := by
  apply liftAxis _ (totalConvex l) _ _ _ 0 (hx 0)
  intro i
  apply liftAxis _ (totalConvex l) _ (B 1) _ 1 (by simpa using hx 1)
  intro j
  apply liftAxis _ (totalConvex l) _ (B 2) _ 2 (by simpa using hx 2)
  intro k
  have hv := every4_true (every4_true (every4_true (Bool.and_eq_true_iff.mp hl).2 i) j) k
  have hh : ((l.map (cycle (B 0 i) (B 1 j) (B 2 k))).sum : ℝ) ≤ 512 * (l.length : ℝ) := by
    exact_mod_cast of_decide_eq_true hv
  rw [total_cast] at hh
  convert hh using 2
  funext d
  fin_cases d <;> rfl

lemma total_strict (x : Cloud) (l : List Rank) (h : ∀ p ∈ l, 512 < cost p x) :
    512 * (l.length : ℝ) ≤ total l x ∧ (l ≠ [] → 512 * (l.length : ℝ) < total l x) := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    have ht := (ih (fun q hq => h q (List.mem_cons_of_mem _ hq))).1
    have hp := h p (by simp)
    have he : total (p :: l) x = cost p x + total l x := by simp [total]
    rw [he, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith
    · intro _
      linarith

theorem test_sound (B : Box) (t : Tree) (x : Cloud) (hx : ∀ d, Inside (B d) (x d))
    (ht : test B t = true) : ∃ p : Equiv.Perm Label, cost p x ≤ 512 := by
  induction t generalizing B with
  | tip l =>
    rw [test] at ht
    have hb := leaf_bound B l x hx ht
    simp only [leafOK, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at ht
    by_contra! h
    apply (not_lt_of_ge hb)
    have hn : l ≠ [] := by intro he; subst l; simp at ht
    apply (total_strict x l ?_).2 hn
    intro p hp
    exact h (Equiv.ofBijective p (Finite.injective_iff_bijective.mp (valid_inj (ht.1.2 p hp))))
  | cut d i j l r ihl ihr =>
    rw [test] at ht
    simp only [Bool.and_eq_true, bne_iff_ne] at ht
    rcases splitBox B x d i j ht.1.1.1 (fun a => eq_of_beq (every5_true ht.1.1.2 a)) hx with hl | hr
    · exact ihl _ hl ht.1.2
    · exact ihr _ hr ht.2
end
end Arxiv.«2603.22010».Five

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Arxiv.«2603.22010».Five
noncomputable section

lemma pad (f : Vec) (hf : Antitone f) (hb : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (r : Rank) :
    ∃ v, Inside (rootAxis r) v ∧ ∀ a b,
      4 * (f (r a) - f (r b))^2 ≤ (v a - v b)^2 := by
  let q := fun i : Label => if i = 0 then (1 : ℝ) else f i - f 4
  have h0 : q 0 = 1 := by simp [q]
  have h4 : q 4 = 0 := by norm_num [q]
  have ha : Antitone q := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      rw [h0]
      unfold q
      split
      · exact le_rfl
      · linarith [(hb j).2, (hb 4).1]
    have hj : j ≠ 0 := fun hj => hi (le_antisymm (hj ▸ hij : i ≤ 0) (Fin.zero_le i))
    simpa [q,hi,hj] using hf hij
  let w : Slot → ℝ := ![q 0 - q 1, q 1 - q 2, q 2 - q 3, q 3 - q 4]
  refine ⟨fun a => 2 * q (r a), ⟨w, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k
    · exact sub_nonneg.mpr (ha (show (0 : Label) ≤ 1 by decide))
    · exact sub_nonneg.mpr (ha (show (1 : Label) ≤ 2 by decide))
    · exact sub_nonneg.mpr (ha (show (2 : Label) ≤ 3 by decide))
    · exact sub_nonneg.mpr (ha (show (3 : Label) ≤ 4 by decide))
  · simp [Fin.sum_univ_four,w,h0,h4]
  · funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realRow, rootAxis, Fin.sum_univ_four]
    generalize r a = k
    fin_cases k <;> norm_num [w,h4] <;> ring
  · intro a b
    dsimp only
    have gap : 0 ≤ 1 - (f 0 - f 4) := by linarith [(hb 0).2, (hb 4).1]
    by_cases ha0 : r a = 0 <;> by_cases hb0 : r b = 0
    · simp [ha0,hb0]
    · rw [ha0,h0,show q (r b) = f (r b) - f 4 by simp [q,hb0]]
      linarith only [mul_nonneg gap (sub_nonneg.mpr (hf (show (0 : Label) ≤ r b from Fin.zero_le _))),
        sq_nonneg (1 - (f 0 - f 4))]
    · rw [hb0,h0,show q (r a) = f (r a) - f 4 by simp [q,ha0]]
      linarith only [mul_nonneg gap (sub_nonneg.mpr (hf (show (0 : Label) ≤ r a from Fin.zero_le _))),
        sq_nonneg (1 - (f 0 - f 4))]
    · simp only [q,ite_eq_right ha0,ite_eq_right hb0]
      exact le_of_eq (by ring)

lemma sorted_pad (x : Vec) (hx : ∀ a, x a ∈ Set.Icc (0 : ℝ) 1) (e : Equiv.Perm Label)
    (r : Rank) (hr : (∀ i, (Tuple.sort x).symm (e i) = r i) ∨
      (∀ i, (Tuple.sort x).symm (e i) = (r i).rev)) :
    ∃ v, Inside (rootAxis r) v ∧ ∀ a b,
      4 * (x (e a) - x (e b))^2 ≤ (v a - v b)^2 := by
  let g := x ∘ (Tuple.sort x)
  have hg : Monotone g := Tuple.monotone_sort x
  have he (i : Label) : x (e i) = g ((Tuple.sort x).symm (e i)) := by simp [g]
  rcases hr with hr | hr
  · obtain ⟨v,hv,h⟩ := pad (fun i => 1 - g i) (fun _ _ hij => sub_le_sub_left (hg hij) _)
      (fun i => by have hh : g i ∈ Set.Icc (0 : ℝ) 1 := hx _; exact ⟨by linarith [hh.2], by linarith [hh.1]⟩) r
    refine ⟨v,hv,fun a b => ?_⟩
    rw [he a,he b,hr a,hr b]
    linarith only [h a b]
  · obtain ⟨v,hv,h⟩ := pad (fun i => g i.rev) (fun _ _ hij => hg (Fin.rev_le_rev.mpr hij))
      (fun _ => hx _) r
    refine ⟨v,hv,fun a b => ?_⟩
    rw [he a,he b,hr a,hr b]
    exact h a b

def ranks (t : ℕ × ℕ × Tree) : Dim → Rank := ![id, digit t.1, digit t.2.1]
def Covers (ts : List (ℕ × ℕ × Tree)) : Prop :=
  ∀ a : Dim → Equiv.Perm Label, ∃ t ∈ ts, ∃ e : Equiv.Perm Label, ∃ d : Equiv.Perm Dim,
    ∀ k, (∀ i, a (d k) (e i) = ranks t k i) ∨ (∀ i, a (d k) (e i) = (ranks t k i).rev)

lemma reduce (ts : List (ℕ × ℕ × Tree)) (hc : Covers ts) (ht : ts.all check = true)
    (x : Label → Point3) (hx : ∀ a k, x a k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Equiv.Perm Label, ∑ i, (let u := ∑ k, (x (p i) k - x (p (finRotate 5 i)) k)^2
                                  u ^ 2 + 2*u) ≤ (32 : ℝ) := by
  obtain ⟨t,hm,e,d,hr⟩ := hc (fun k => (Tuple.sort (fun a => x a k)).symm)
  have hh (k : Dim) := sorted_pad (fun a => x a (d k)) (fun a => hx a _) e (ranks t k) (hr k)
  choose v hv hg using hh
  have hinside : ∀ k, Inside (rootBox (digit t.1) (digit t.2.1) k) (v k) := by
    intro k
    fin_cases k
    · exact hv 0
    · exact hv 1
    · exact hv 2
  obtain ⟨p,hp⟩ := test_sound _ t.2.2 v hinside (List.all_eq_true.mp ht t hm)
  refine ⟨p.trans e, ?_⟩
  have hedge (a b : Label) :
      16 * ((∑ k, (x (e a) k - x (e b) k)^2)^2 + 2 * (∑ k, (x (e a) k - x (e b) k)^2))
        ≤ price a b v := by
    let u := ∑ k, (x (e a) k - x (e b) k)^2
    have hu : 0 ≤ u := by unfold u; positivity
    have he : 4 * u ≤ dist2 a b v := by
      unfold u dist2
      rw [← Equiv.sum_comp d (fun k => (x (e a) k - x (e b) k)^2), Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => hg k a b)
    unfold price
    linarith only [he, pow_le_pow_left₀ (show 0 ≤ 4 * u by positivity) he 2]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hedge (p i) (p (finRotate 5 i)))
  rw [← Finset.mul_sum] at hl
  have heq : (∑ i, price (p i) (p (finRotate 5 i)) v) = cost p v := by
    rw [Fin.sum_univ_five]
    rfl
  rw [heq] at hl
  simp only [Equiv.trans_apply]
  linarith only [hl,hp]
end
end Arxiv.«2603.22010».Five

namespace Arxiv.«2603.22010».Five
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
def part0 : List (ℕ × ℕ × Tree) := [
  (2930, 2930, (.tip [digit 2930])),
  (2930, 2430, (.tip [digit 2930])),
  (2930, 2830, (.tip [digit 2430])),
  (2930, 2230, (.tip [digit 2430])),
  (2930, 1830, (.tip [digit 2930])),
  (2930, 1730, (.tip [digit 2930])),
  (2930, 2410, (.tip [digit 1830])),
  (2930, 2790, (.tip [digit 1730])),
  (2930, 2170, (.tip [digit 1730])),
  (2930, 1790, (.tip [digit 1830])),
  (2930, 1670, (.tip [digit 1830])),
  (2930, 2110, (.tip [digit 2430])),
  (2930, 2690, (.tip [digit 1730, digit 2430])),
  (2930, 2070, (.tip [digit 1730, digit 2430])),
  (2930, 1490, (.tip [digit 2430])),
  (2930, 1470, (.tip [digit 2430])),
  (2930, 1210, (.tip [digit 2930])),
  (2930, 1110, (.tip [digit 2930])),
  (2930, 1190, (.tip [digit 2930])),
  (2930, 1070, (.tip [digit 2930])),
  (2930, 990, (.tip [digit 2930])),
  (2930, 970, (.tip [digit 2930])),
  (2930, 2426, (.tip [digit 2930])),
  (2930, 2226, (.tip [digit 2430])),
  (2930, 1826, (.tip [digit 2930])),
  (2930, 1726, (.tip [digit 2930])),
  (2930, 1778, (.tip [digit 2430])),
  (2930, 2102, (.tip [digit 1830]))]
theorem checked0 : part0.all check = true := by decide +kernel
def part1 : List (ℕ × ℕ × Tree) := [
  (2930, 1478, (.tip [digit 1830])),
  (2930, 1102, (.tip [digit 1730])),
  (2930, 1178, (.tip [digit 1730, digit 2430])),
  (2930, 978, (.tip [digit 1730])),
  (2430, 2830, (.tip [digit 2430])),
  (2430, 2230, (.tip [digit 2430])),
  (2430, 2910, (.tip [digit 1830])),
  (2430, 2790, (.tip [digit 1730])),
  (2430, 2170, (.tip [digit 1730])),
  (2430, 2710, (.tip [digit 2430])),
  (2430, 2110, (.tip [digit 2430])),
  (2430, 2690, (.tip [digit 2430])),
  (2430, 2070, (.tip [digit 2430])),
  (2430, 1490, (.tip [digit 2430])),
  (2430, 1470, (.tip [digit 2430])),
  (2430, 2926, (.tip [digit 2930])),
  (2430, 2826, (.tip [digit 2430])),
  (2430, 2226, (.tip [digit 2430])),
  (2430, 2902, (.tip [digit 2930])),
  (2430, 2778, (.tip [digit 2930])),
  (2430, 2702, (.tip [digit 1830])),
  (2430, 2102, (.tip [digit 1830])),
  (2430, 2678, (.tip [digit 2930])),
  (2430, 1478, (.tip [digit 1830])),
  (2430, 2886, (.tip [digit 1830])),
  (2430, 2766, (.tip [digit 1730])),
  (2430, 2882, (.tip [digit 2930])),
  (2430, 2758, (.tip [digit 2930]))]
theorem checked1 : part1.all check = true := by decide +kernel
def part2 : List (ℕ × ℕ × Tree) := [
  (2430, 2642, (.tip [digit 1730])),
  (2430, 2638, (.tip [digit 2930])),
  (2430, 2586, (.tip [digit 2430])),
  (2430, 2566, (.tip [digit 2430])),
  (2430, 2582, (.tip [digit 1830])),
  (2830, 1830, (.tip [digit 2830, digit 2430, digit 2930])),
  (2830, 2910, (.tip [digit 1830])),
  (2830, 2410, (.tip [digit 1830])),
  (2830, 2790, (.tip [digit 1730, digit 1830])),
  (2830, 2170, (.tip [digit 1730])),
  (2830, 1790, (.tip [digit 1830])),
  (2830, 1670, (.tip [digit 1830])),
  (2830, 1210, (.tip [digit 2830, digit 2430, digit 2930])),
  (2830, 1190, (.tip [digit 1830, digit 2830])),
  (2830, 1070, (.tip [digit 2830])),
  (2830, 2426, (.tip [digit 2430])),
  (2830, 1826, (.tip [digit 2830, digit 2430, digit 2930])),
  (2830, 2902, (.tip [digit 2430])),
  (2830, 2402, (.tip [digit 2430])),
  (2830, 2778, (.tip [digit 2430, digit 2930])),
  (2830, 1778, (.tip [digit 2430])),
  (2830, 1202, (.tip [digit 1730, digit 2230, digit 2430])),
  (2830, 1178, (.tip [digit 2230, digit 2430])),
  (2830, 2886, (.tip [digit 1830])),
  (2830, 2386, (.tip [digit 1830])),
  (2830, 2766, (.tip [digit 1730, digit 1830])),
  (2830, 1766, (.tip [digit 1830])),
  (2830, 2882, (.tip [digit 2430]))]
theorem checked2 : part2.all check = true := by decide +kernel
def part3 : List (ℕ × ℕ × Tree) := [
  (2830, 2382, (.tip [digit 2430])),
  (2830, 2758, (.tip [digit 2430, digit 2930])),
  (2830, 2642, (.tip [digit 1730, digit 2230, digit 2430])),
  (2830, 2638, (.tip [digit 2830, digit 2430, digit 2930])),
  (2230, 1830, (.tip [digit 2830, digit 2430, digit 2930])),
  (2230, 2410, (.tip [digit 1830])),
  (2230, 2790, (.tip [digit 1830])),
  (2230, 2170, (.tip [digit 1830])),
  (2230, 1790, (.tip [digit 1830])),
  (2230, 1670, (.tip [digit 1830])),
  (2230, 2710, (.tip [digit 2430])),
  (2230, 2690, (.tip [digit 2230, digit 2430])),
  (2230, 2070, (.tip [digit 2230])),
  (2230, 1490, (.tip [digit 2430])),
  (2230, 1470, (.tip [digit 2430])),
  (2230, 1210, (.tip [digit 2830, digit 2430, digit 2930])),
  (2230, 1110, (.tip [digit 2830, digit 2430, digit 2930])),
  (2230, 1190, (.tip [digit 2830, digit 2430])),
  (2230, 1070, (.tip [digit 2830])),
  (2230, 990, (.tip [digit 2430, digit 2930])),
  (2230, 970, (.tip [digit 2930])),
  (2230, 2426, (.tip [digit 2430])),
  (2230, 2826, (.tip [digit 2430])),
  (2230, 1826, (.tip [digit 2830, digit 2430, digit 2930])),
  (2230, 1726, (.tip [digit 2830, digit 2430, digit 2930])),
  (2230, 2902, (.tip [digit 2430])),
  (2230, 2402, (.tip [digit 2430])),
  (2230, 2778, (.tip [digit 2430, digit 2930]))]
theorem checked3 : part3.all check = true := by decide +kernel
def part4 : List (ℕ × ℕ × Tree) := [
  (2230, 1778, (.tip [digit 2430])),
  (2230, 2702, (.tip [digit 1830])),
  (2230, 2102, (.tip [digit 1830])),
  (2230, 2678, (.tip [digit 2830, digit 2430])),
  (2230, 1478, (.tip [digit 1830])),
  (2230, 1202, (.tip [digit 1730, digit 2230, digit 2430])),
  (2230, 1102, (.tip [digit 1730, digit 2230, digit 2430])),
  (2230, 1178, (.tip [digit 2230, digit 2430])),
  (2230, 978, (.tip [digit 1830])),
  (2230, 2886, (.tip [digit 1830])),
  (2230, 2386, (.tip [digit 1830])),
  (2230, 2766, (.tip [digit 1830])),
  (2230, 1766, (.tip [digit 1830])),
  (2230, 2882, (.tip [digit 2430])),
  (2230, 2382, (.tip [digit 2430])),
  (2230, 2758, (.tip [digit 2430, digit 2930])),
  (2230, 1758, (.tip [digit 2430])),
  (2230, 2642, (.tip [digit 1730, digit 2230, digit 2430])),
  (2230, 2638, (.tip [digit 2830, digit 2430, digit 2930])),
  (2230, 1142, (.tip [digit 1830])),
  (2230, 2586, (.tip [digit 2430])),
  (2230, 2566, (.tip [digit 2230, digit 2430])),
  (2230, 2582, (.tip [digit 1830])),
  (2230, 2558, (.tip [digit 2830, digit 2430])),
  (2230, 2542, (.tip [digit 1730, digit 2230, digit 2430])),
  (2230, 2538, (.tip [digit 2830, digit 2430, digit 2930])),
  (1730, 2410, (.tip [digit 1730])),
  (1730, 2790, (.tip [digit 1730]))]
theorem checked4 : part4.all check = true := by decide +kernel
def part5 : List (ℕ × ℕ × Tree) := [
  (1730, 2170, (.tip [digit 1730])),
  (1730, 1790, (.tip [digit 1730])),
  (1730, 1670, (.tip [digit 1830])),
  (1730, 2710, (.tip [digit 2230, digit 2430, digit 2930])),
  (1730, 2690, (.tip [digit 2230, digit 2930])),
  (1730, 2070, (.tip [digit 2230])),
  (1730, 2426, (.tip [digit 2930])),
  (1730, 2826, (.tip [digit 2830, digit 2430, digit 2930])),
  (1730, 2402, (.tip [digit 2930])),
  (1730, 2778, (.tip [digit 2930])),
  (1730, 1778, (.tip [digit 2430, digit 2930])),
  (1730, 2702, (.tip [digit 1830, digit 2830, digit 2930])),
  (1730, 2678, (.tip [digit 2930])),
  (1730, 2386, (.tip [digit 1730])),
  (1730, 2766, (.tip [digit 1730])),
  (1730, 1766, (.tip [digit 1730])),
  (1730, 2882, (.tip [digit 2930])),
  (1730, 2382, (.tip [digit 2930])),
  (1730, 1758, (.tip [digit 2430, digit 2930])),
  (1730, 1142, (.tip [digit 1830, digit 2830, digit 2930])),
  (1730, 1138, (.tip [digit 2230, digit 2430, digit 2930])),
  (2410, 2710, (.tip [digit 1830, digit 2430])),
  (2410, 2110, (.tip [digit 1830, digit 2430])),
  (2410, 2690, (.tip [digit 2410, digit 1730])),
  (2410, 2070, (.tip [digit 2410, digit 1730])),
  (2410, 1490, (.tip [digit 2410, digit 1830, digit 2430])),
  (2410, 1470, (.tip [digit 2410, digit 1830, digit 2430])),
  (2410, 2826, (.tip [digit 1830]))]
theorem checked5 : part5.all check = true := by decide +kernel
def part6 : List (ℕ × ℕ × Tree) := [
  (2410, 2226, (.tip [digit 1830])),
  (2410, 1826, (.tip [digit 1730])),
  (2410, 1726, (.tip [digit 1730])),
  (2410, 2778, (.tip [digit 2910, digit 1830, digit 2930])),
  (2410, 1778, (.tip [digit 2410, digit 1830, digit 2430])),
  (2410, 2702, (.tip [digit 1830])),
  (2410, 2102, (.tip [digit 1830])),
  (2410, 2678, (.tip [digit 2910, digit 1830])),
  (2410, 1202, (.tip [digit 1730])),
  (2410, 1102, (.tip [digit 1730])),
  (2410, 1178, (.tip [digit 2410, digit 1730])),
  (2410, 2586, (.tip [digit 2430])),
  (2410, 2566, (.tip [digit 2410])),
  (2410, 2582, (.tip [digit 1830])),
  (2410, 2542, (.tip [digit 1730])),
  (2790, 2710, (.tip [digit 2110, digit 1730, digit 2430])),
  (2790, 2110, (.tip [digit 2110, digit 1730, digit 2430])),
  (2790, 1490, (.tip [digit 2410, digit 1730, digit 2430])),
  (2790, 1470, (.tip [digit 2410, digit 1730, digit 2430])),
  (2790, 1210, (.tip [digit 2710, digit 1730, digit 2930])),
  (2790, 1110, (.tip [digit 2710, digit 1730, digit 2930])),
  (2790, 1190, (.cut 0 2 1 (.tip [digit 2710, digit 1730, digit 2830]) (.tip [digit 2710, digit 2910, digit 1730]))),
  (2790, 1070, (.cut 0 2 1 (.tip [digit 2710, digit 1730, digit 2830]) (.tip [digit 2710, digit 2910, digit 1730]))),
  (2790, 990, (.cut 1 2 1 (.tip [digit 2910, digit 1730, digit 2930]) (.tip [digit 2690, digit 1730, digit 2930])))]
theorem checked6 : part6.all check = true := by decide +kernel
def part7 : List (ℕ × ℕ × Tree) := [
  (2790, 970, (.cut 1 2 1 (.tip [digit 2910, digit 1730, digit 2930]) (.tip [digit 2690, digit 1730, digit 2930]))),
  (2790, 2426, (.tip [digit 1730])),
  (2790, 2226, (.tip [digit 1730, digit 1830])),
  (2790, 1826, (.tip [digit 1730])),
  (2790, 1726, (.tip [digit 1730])),
  (2790, 2402, (.tip [digit 2410, digit 1730, digit 2930])),
  (2790, 1778, (.tip [digit 2410, digit 1730, digit 2430])),
  (2790, 2386, (.tip [digit 1730])),
  (2790, 1766, (.tip [digit 2710, digit 1730, digit 1830])),
  (2790, 1758, (.tip [digit 2410, digit 1730, digit 2430])),
  (2790, 1138, (.tip [digit 2110, digit 1730, digit 2430])),
  (2170, 2110, (.tip [digit 2110, digit 1730, digit 2430])),
  (2170, 1490, (.tip [digit 2410, digit 1730, digit 2430])),
  (2170, 1110, (.tip [digit 2710, digit 1730, digit 2930])),
  (2170, 1190, (.cut 0 2 1 (.tip [digit 2710, digit 1730, digit 2830]) (.tip [digit 2710, digit 2910, digit 1730]))),
  (2170, 990, (.cut 1 2 1 (.tip [digit 2910, digit 1730, digit 2930]) (.tip [digit 2690, digit 1730, digit 2930]))),
  (2170, 970, (.cut 1 2 1 (.tip [digit 2910, digit 1730, digit 2930]) (.tip [digit 2690, digit 1730, digit 2930]))),
  (2170, 2426, (.tip [digit 1730])),
  (2170, 2226, (.tip [digit 1730])),
  (2170, 1826, (.tip [digit 1730])),
  (2170, 1726, (.tip [digit 1730])),
  (2170, 2402, (.tip [digit 2410, digit 1730, digit 2930])),
  (2170, 2778, (.cut 1 2 1 (.tip [digit 2910, digit 1730, digit 2930]) (.tip [digit 2690, digit 1730, digit 2930])))]
theorem checked7 : part7.all check = true := by decide +kernel
def part8 : List (ℕ × ℕ × Tree) := [
  (2170, 1778, (.tip [digit 2410, digit 1730, digit 2430])),
  (2170, 2702, (.tip [digit 2110, digit 1730, digit 1830])),
  (2170, 2102, (.tip [digit 2110, digit 1730, digit 1830])),
  (2170, 2386, (.tip [digit 1730])),
  (2170, 2766, (.tip [digit 1730])),
  (2170, 1766, (.tip [digit 2710, digit 1730, digit 1830])),
  (2170, 2382, (.tip [digit 2410, digit 1730, digit 2930])),
  (2170, 2758, (.cut 1 2 1 (.tip [digit 2910, digit 1730, digit 2930]) (.tip [digit 2690, digit 1730, digit 2930]))),
  (2170, 1758, (.tip [digit 2410, digit 1730, digit 2430])),
  (2170, 2642, (.tip [digit 1730])),
  (2170, 2638, (.tip [digit 2710, digit 1730, digit 2930])),
  (2170, 1142, (.tip [digit 2110, digit 1730, digit 1830])),
  (2170, 1138, (.tip [digit 2110, digit 1730, digit 2430])),
  (2170, 2586, (.tip [digit 2110, digit 1730, digit 2430])),
  (2170, 2566, (.tip [digit 2410])),
  (2170, 2582, (.tip [digit 2110, digit 1730, digit 1830])),
  (2170, 2558, (.cut 0 2 1 (.tip [digit 2710, digit 1730, digit 2830]) (.tip [digit 2710, digit 2910, digit 1730]))),
  (2170, 2542, (.tip [digit 1730])),
  (2170, 2538, (.tip [digit 2710, digit 1730, digit 2930])),
  (1790, 2110, (.tip [digit 2110, digit 1830, digit 2430])),
  (1790, 2690, (.cut 0 2 1 (.tip [digit 2110, digit 2230, digit 1830]) (.tip [digit 2110, digit 2410, digit 1830]))),
  (1790, 1490, (.cut 2 2 1 (.tip [digit 2110, digit 1830, digit 2430]) (.tip [digit 2910, digit 1830, digit 2430]))),
  (1790, 1470, (.cut 2 2 1 (.tip [digit 2110, digit 1830, digit 2430]) (.tip [digit 2910, digit 1830, digit 2430])))]
theorem checked8 : part8.all check = true := by decide +kernel
def part9 : List (ℕ × ℕ × Tree) := [
  (1790, 990, (.tip [digit 2910, digit 1830, digit 2930])),
  (1790, 2226, (.tip [digit 1830])),
  (1790, 1826, (.tip [digit 1830, digit 2930])),
  (1790, 1726, (.tip [digit 1830, digit 2930])),
  (1790, 2402, (.tip [digit 2910, digit 1830, digit 2930])),
  (1790, 1778, (.cut 1 2 1 (.tip [digit 2410, digit 1830, digit 2430]) (.tip [digit 2790, digit 1830, digit 2430]))),
  (1790, 2702, (.tip [digit 1830])),
  (1790, 2102, (.tip [digit 1830])),
  (1790, 2678, (.tip [digit 2910, digit 1830])),
  (1790, 1478, (.tip [digit 1830])),
  (1790, 1202, (.tip [digit 2710, digit 1730, digit 1830])),
  (1790, 1102, (.tip [digit 2710, digit 1730, digit 1830])),
  (1790, 1178, (.cut 2 2 1 (.tip [digit 2110, digit 1730, digit 1830]) (.tip [digit 2110, digit 1830, digit 2430]))),
  (1790, 978, (.tip [digit 2710, digit 1730, digit 1830])),
  (1790, 2766, (.tip [digit 2710, digit 1730, digit 1830])),
  (1790, 2758, (.tip [digit 2910, digit 1830, digit 2930])),
  (1790, 1758, (.cut 1 2 1 (.tip [digit 2410, digit 1830, digit 2430]) (.tip [digit 2790, digit 1830, digit 2430]))),
  (1790, 2642, (.tip [digit 2710, digit 1730, digit 1830])),
  (1790, 2638, (.tip [digit 2710, digit 1830, digit 2930])),
  (1790, 2566, (.cut 0 2 1 (.tip [digit 2110, digit 2230, digit 1830]) (.tip [digit 2110, digit 2410, digit 1830]))),
  (1790, 2542, (.tip [digit 2710, digit 1730, digit 1830])),
  (1790, 2538, (.tip [digit 2930])),
  (1670, 1490, (.cut 2 2 1 (.tip [digit 2110, digit 1830, digit 2430]) (.tip [digit 2910, digit 1830, digit 2430])))]
theorem checked9 : part9.all check = true := by decide +kernel
def part10 : List (ℕ × ℕ × Tree) := [
  (1670, 1470, (.cut 2 2 1 (.tip [digit 2110, digit 1830, digit 2430]) (.tip [digit 2910, digit 1830, digit 2430]))),
  (1670, 1110, (.tip [digit 2710, digit 1830, digit 2930])),
  (1670, 2426, (.tip [digit 1830])),
  (1670, 1826, (.tip [digit 1830])),
  (1670, 1726, (.tip [digit 1830])),
  (1670, 2402, (.tip [digit 2910, digit 1830, digit 2930])),
  (1670, 1778, (.cut 1 2 1 (.tip [digit 2410, digit 1830, digit 2430]) (.tip [digit 2790, digit 1830, digit 2430]))),
  (1670, 1202, (.tip [digit 2710, digit 1730, digit 1830])),
  (1670, 2386, (.tip [digit 1830])),
  (1670, 1766, (.tip [digit 1830])),
  (1670, 2382, (.tip [digit 2910, digit 1830, digit 2930])),
  (1670, 1758, (.cut 1 2 1 (.tip [digit 2410, digit 1830, digit 2430]) (.tip [digit 2790, digit 1830, digit 2430]))),
  (1670, 2642, (.tip [digit 2710, digit 1730, digit 1830])),
  (1670, 2638, (.tip [digit 2710, digit 1830, digit 2930])),
  (1670, 1142, (.tip [digit 1830])),
  (1670, 1138, (.tip [digit 2110, digit 1830, digit 2430])),
  (1670, 2566, (.cut 0 2 1 (.tip [digit 2110, digit 2230, digit 1830]) (.tip [digit 2110, digit 2410, digit 1830]))),
  (1670, 2582, (.tip [digit 1830])),
  (1670, 2558, (.tip [digit 2910])),
  (1670, 2542, (.tip [digit 2710, digit 1730, digit 1830])),
  (1670, 2538, (.tip [digit 2930]))]
theorem checked10 : part10.all check = true := by decide +kernel
def part11 : List (ℕ × ℕ × Tree) := [
  (2690, 1190, (.cut 0 2 1 (.cut 1 2 1 (.tip [digit 2790, digit 2830, digit 2830, digit 2430]) (.tip [digit 2710, digit 1730, digit 2830, digit 2830])) (.cut 1 2 1 (.tip [digit 2790, digit 2910, digit 2910, digit 2430]) (.tip [digit 2710, digit 2910, digit 2910, digit 1730])))),
  (2690, 2426, (.tip [digit 2430])),
  (2690, 2226, (.tip [digit 2230, digit 2430])),
  (2690, 1826, (.tip [digit 1730, digit 2230])),
  (2690, 1726, (.tip [digit 2230, digit 2930])),
  (2690, 2102, (.cut 1 2 1 (.tip [digit 2110, digit 1830, digit 2430]) (.tip [digit 2110, digit 1730, digit 1830]))),
  (2070, 1190, (.cut 0 2 1 (.cut 1 2 1 (.tip [digit 2790, digit 2830, digit 2830, digit 2430]) (.tip [digit 2710, digit 1730, digit 2830, digit 2830])) (.cut 1 2 1 (.tip [digit 2790, digit 2910, digit 2910, digit 2430]) (.tip [digit 2710, digit 2910, digit 2910, digit 1730])))),
  (2070, 2426, (.tip [digit 2430])),
  (2070, 2226, (.tip [digit 2230])),
  (2070, 2102, (.cut 1 2 1 (.tip [digit 2110, digit 1830, digit 2430]) (.tip [digit 2110, digit 1730, digit 1830]))),
  (2070, 2678, (.cut 0 2 1 (.cut 1 2 1 (.tip [digit 2790, digit 2830, digit 2830, digit 2430]) (.tip [digit 2710, digit 1730, digit 2830, digit 2830])) (.cut 1 2 1 (.tip [digit 2790, digit 2910, digit 2910, digit 2430]) (.tip [digit 2710, digit 2910, digit 2910, digit 1730])))),
  (2070, 2386, (.tip [digit 2410, digit 1830])),
  (2070, 1766, (.cut 0 2 1 (.tip [digit 2110, digit 2230, digit 1830]) (.tip [digit 2110, digit 2410, digit 1830]))),
  (2070, 2382, (.tip [digit 2430, digit 2930])),
  (2070, 1758, (.tip [digit 2410, digit 2430])),
  (2070, 2642, (.tip [digit 2230]))]
theorem checked11 : part11.all check = true := by decide +kernel
def part12 : List (ℕ × ℕ × Tree) := [
  (2070, 2638, (.cut 1 2 1 (.tip [digit 2690, digit 2430, digit 2930]) (.tip [digit 2690, digit 1730, digit 2930]))),
  (2070, 1142, (.cut 1 2 1 (.tip [digit 2110, digit 1830, digit 2430]) (.tip [digit 2110, digit 1730, digit 1830]))),
  (2070, 1138, (.tip [digit 2230])),
  (2070, 2566, (.tip [digit 2230])),
  (2070, 2558, (.cut 0 2 1 (.cut 1 2 1 (.tip [digit 2790, digit 2830, digit 2830, digit 2430]) (.tip [digit 2710, digit 1730, digit 2830, digit 2830])) (.cut 1 2 1 (.tip [digit 2790, digit 2910, digit 2910, digit 2430]) (.tip [digit 2710, digit 2910, digit 2910, digit 1730])))),
  (2070, 2542, (.tip [digit 2230])),
  (2070, 2538, (.cut 1 2 1 (.tip [digit 2690, digit 2430, digit 2930]) (.tip [digit 2690, digit 1730, digit 2930]))),
  (1490, 2426, (.tip [digit 2430])),
  (1490, 1826, (.tip [digit 2430, digit 2930])),
  (1490, 2402, (.tip [digit 2430])),
  (1490, 1478, (.cut 2 2 1 (.tip [digit 2790, digit 1830, digit 2430]) (.tip [digit 2410, digit 1830, digit 2430]))),
  (1490, 1202, (.tip [digit 2410, digit 2230, digit 2930])),
  (1490, 1102, (.tip [digit 2410, digit 2230, digit 2930])),
  (1490, 978, (.tip [digit 2410, digit 1730, digit 2430])),
  (1490, 2642, (.tip [digit 2410, digit 2230, digit 2930])),
  (1470, 2226, (.tip [digit 2430])),
  (1470, 1726, (.tip [digit 2930])),
  (1470, 2102, (.tip [digit 2790, digit 1830, digit 2430])),
  (1470, 2386, (.tip [digit 2410, digit 1830, digit 2430])),
  (1470, 1766, (.cut 2 2 1 (.tip [digit 2410, digit 1830, digit 2430]) (.tip [digit 2790, digit 1830, digit 2430])))]
theorem checked12 : part12.all check = true := by decide +kernel
def part13 : List (ℕ × ℕ × Tree) := [
  (1470, 2382, (.tip [digit 2430])),
  (1470, 1758, (.tip [digit 2430])),
  (1470, 1142, (.tip [digit 2790, digit 1830, digit 2430])),
  (1470, 1138, (.tip [digit 2430])),
  (1470, 2558, (.cut 0 2 1 (.tip [digit 2790, digit 2830, digit 2430]) (.tip [digit 2790, digit 2910, digit 2430]))),
  (1470, 2542, (.tip [digit 2410, digit 2230, digit 2930])),
  (1470, 2538, (.tip [digit 2690, digit 2430, digit 2930])),
  (1070, 2426, (.tip [digit 2930])),
  (1070, 1826, (.tip [digit 2930])),
  (1070, 2386, (.tip [digit 2910, digit 1830])),
  (1070, 2382, (.tip [digit 2930])),
  (1070, 1758, (.cut 0 2 1 (.tip [digit 2790, digit 2830, digit 2430]) (.tip [digit 2790, digit 2910, digit 2430]))),
  (970, 1726, (.tip [digit 2930])),
  (970, 2386, (.tip [digit 2910, digit 1830, digit 2930])),
  (970, 1766, (.tip [digit 2910, digit 1830, digit 2930])),
  (970, 2382, (.tip [digit 2930])),
  (970, 1142, (.tip [digit 2930]))]
theorem checked13 : part13.all check = true := by decide +kernel
def cert := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13
theorem checked : cert.all check = true := by
  simp only [cert, List.all_append, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, Bool.and_self]
end Arxiv.«2603.22010».Five

namespace Arxiv.«2603.22010»
theorem bollobas_meir_five_certified_cells :
    ∀ t ∈ Five.cert, ∀ x : Five.Cloud,
      (∀ d, Five.Inside (Five.rootBox (Five.digit t.1) (Five.digit t.2.1) d) (x d)) →
      ∃ p : Equiv.Perm Five.Label, Five.cost p x ≤ 512 := by
  intro t ht x hx
  exact Five.test_sound _ t.2.2 x hx (List.all_eq_true.mp Five.checked t ht)
end Arxiv.«2603.22010»

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
namespace Arxiv.«2603.22010».Five
def keys : List ℕ := [2930, 2430, 2830, 1830, 2230, 1730, 2910, 2410, 2710, 1210, 2110, 1110, 2790, 1790, 2690, 1190, 1490, 990, 2170, 1670, 2070, 1070, 1470, 970, 2926, 2426, 2826, 1826, 2226, 1726, 2886, 2386, 2586, 586, 1986, 486, 2766, 1766, 2566, 566, 1366, 366, 2146, 1646, 1946, 446, 1346, 346, 2902, 2402, 2702, 1202, 2102, 1102, 2882, 2382, 2582, 582, 1982, 482]
def rows0 : List (ℕ × ℕ) := [
  (2930, 220603508348272075754096990452441725727428649240924888496109976352028796864147764156107882329763492836154949333920012365059442812441345042052452358251575471783786695394441350472778388195718183754734143689109654607802505812159882413817397690961075076149423310729478520891257296897155432606087887499969752415900003939123680120284981314699877158678853541028017466434706552407055432807160360599292831881622813908884836373563115594922181145527116187107672891194825253397287835831997424939192377612286299384563403083176750727109189949488089116433832949291099250194354140186264755800),
  (2430, 847968189843962061321156031255241409255543825502141596694860357221798591438742385379757622911176213720666479855695810342670540873305877380957108392364189807059117375464823679386793506717647898015932077146059010700471704370765532620113192939272402711230592782111819596479566843436012982311205862677182533787511910802526678868943127148816354526649049317397505807346094688160947135534080534019203481194842142402598660966113765932904817048772579450002081203583357309110569819315105851854109829593074673787615729104479988064840634345928384512476881616537100322732368926016147579168),
  (2830, 1295740095376294950403112136842456526777980774797523371215162867003485585360494732537002141848228044426880862398918569081795762687661219365410146939222152920519363556701055403785834168130609777884759017574929044387536734810272569056222825806162587042081180438022243909750659831780228842883327850080007399892145015858351029320566162797023568835269309929242723127989130481440634382237778823904533465667664408850257910684439476476790355481222685304016296447948695105813811636340462295597070319844050003562076545757831556888721490775111538266396134507013950062641484370958182165976),
  (1830, 1891539776431818903339914452168236989972602175101787347758195644827526993502586056317910144153176573792212237331699515783763747763024962010121577973102884882353607720342066862404099821364609646631050398960073762821967882043342449529109602308681461128987979454147039702803049105014624995990361599300168769584014762665725073170288963299724134149427474594098332085774236225813348394530122207055106718967235401271594426941001964015470414061024009739449822339116103020951788629482135438078472761402935420148666450233482546693524509076774746182408837799535463688919716691456046352200),
  (2230, 1937546493330072881993849931897744720020505298409944873247520662451684641691921248488913948796893712588153082988001706535735509164885110685852480243570821379697984497740189993595491383938449158644431606362303474890034228323229914340632772848412114679566820231911000919273026332906029547143073301570695976199189627091677356920735232736200579158790265211620075902391044343702608855354762664709980395212431195638813581372959504911071237079658161675812530863430575803381798039046185242964403767777442809070633556345323451717605454908298024945425988721057826799893591408818520390288),
  (1730, 2339223233175601799212339951753165007475444737050543256206397318873266267103795846128376454896162691593438923055089368259619685220945768352093797734749831079304579483345413424139306617719203425215669441767066967743541633762426250047723342069960157749815990982431233549566856992274031934599104587258246118055307767750080523148465230276808843194108807526016817363404670617363795497531605179656293864468586045768265636722864169348789512874158133095557063276840888420204041731379344447455536137541536982379421953803504559642708809646448472278212815342751940003177695708390654317568),
  (2910, 995653558046753217940320677344153501188950530560625583784939862928317299027074800558917462509947143680446664748351752176260435161268570172013829485529994358238079395294580240694643336325561753323533291730627968563096424488622244476423076817866955869448024139317990618132981361114168908933855566693603536807082434233965444080728404259087798978172006424965072036067990969530082048555028221119643192567331279377282894417540760425465631587804739735620537473992358995456748952982882733633953266677165673306835804496665839221830360597794512854816832268085351437558008748506227562591),
  (2410, 2637858215625251690869589087695083278438550996893976230095530685025538880766001590598967372341859015116775822776915467345771232605991016523546579522023382949982361232445285945641003668353401662795111946496063027291220440853077904756853595928491037180794693355236280894355026112242722845938711208566428093474226990166238893219909442194395560804089204783190693506752455225626955551484843957706853518052726010274154416529500167711693926606813997259363250990631190642695105326441003201202561958395490306673858082783811253781475578747071589056719427440387944214358186056486075228344),
  (2710, 2772903369928892483510566838308799775554567303419539684896664178799182071518931333514402800132011437612056342519650826506362217366145068214725312982557277216846835307465843326336522653577367154800790729154939213747016375213616859398177360010286106458723019737951750403940985437784748718253930491275127554400545858468331744891183551272753464129597091273257990292889939773985945137369829391186625929457673401593072672191678390649994355244446139877834050519015787879521282708666068782405010149878176236371068600949789809286423187921357667544432064273778660830110520539848152831991),
  (1210, 3249770609423387700343936202725742233180291272859456251297692245669903916677596997144064992687528175312009756533445308671362430711186003601869472363285182759077580064193602408595580237732720812812309305317715161423251063074590941272014983874355308887903315388247014656873604224755354567500789166464259369039771093179937030430797942018282624497442539071246012569663270544181833261299696248891003511873283973907287303081947833548034807975635237138342409724024099043064149296945427446548413606666637890002540538614882132668243157768205071085761733021287205525527512038878206418920)]
def rows1 : List (ℕ × ℕ) := [
  (2110, 4070618547898975231855225365492074862140422243844397138237200276264813130613565575828857465625269079662032805118779589513074003696937438158486874478836987705055314347465030243293537405162313587855527183166577105869937874187650984580431965751692529815541215810411064484956737799780287932088457560115931068581228242707596828124643753345491522945386223961157699656108785259742830008920590133455224962036363722799103660898363370795574957843492980221498778007531205773328460402254775059105840789277790731655949406111099795573421809628976380402627937870864572073897444857369880649808),
  (1110, 1928650648164651791538256675305101208201432402898163785948215376510898222985719543656058556003015762794757532869971402954676336727966578826004812181319239961073365515433874977513847607418466407306145320190384358862587422365576693478349079210476141881575202514208698793270986278044273205785594955409969171000388758756506740719693747271329810131797088590190291646682063391060272355652307013087208265737966628323931918069741491943828474226080212057161699150136662202214430926775521563072840520152264436646091781210841371498324515485001323653164323673770508895597411448039117499552),
  (2790, 1450849035653932757195598984192117655199333139445163862770331396695528554802125365319012139324096365750239152445115665743234760696384015751538511176685590588011592346373581063665067158765100541792810504576744470791128813170360255463829893871089553036496752667684014569324739216190749200133566894079942392930231801733987453985197028635304776000763680620652179408621890848937390794481291148840733951540320856470247874533395676645134322379818194994762033839235868018525812704215472694467200872088694217480089312110265596201162642727088060677702865189195978690689669986754981932400),
  (1790, 4027148718680927899879643413061905523170012978106678923434012610766633530200004054343828953092332700526289598755662234219528364572027801735182299795980173545566026273663291000538880653997276228303233274760282292278683076287333104282790149252441070697869617438174623941175591459909136313115600878930267517058198952933154160876078536822242913138503015884326083989181218293764154055419421705163630857201951480427326860053527154982490911430028375313149657786240126068769697875911600322705319468864831771005095628610821298864748653401685151703297276230327163990531943260105551824608),
  (2690, 2153251665023590657223387535259763226031067135235622509684550700534627500547858942744499339030237687788305290202183310148954170111890594908759923070751084268067367536893046464684077211569121075332068400590609481020188541678239445035864453342534362923781627345538738709169663708417518645899628975989790933025719826394251901754466871612981365753717594957112066680886655190309952739176232837571579410955514761614237358249973353994478549705842358344570702247630174044298307101731959826961147416478949554560101083189442288229112888324320977950521367773076895526799639852086483594504),
  (1190, 4742325937502497263803189292849892215847205944689684630771400235010203347317941204505214806636440532689460062705631283027188887232183149273080501152418483974749464696642319937740221462593783372995644542287529155519929539478807093257763508288228423610919010161133894353653979697958198878369837872084988752486875311145907470738953383677959501275422774170709629076465986875013224162610786828052151067137095069491016293816056418846867473826238333178217689254136009353080998541253465798969448704875097731824694027205068829078460827813769025411830006647705573720184624982533462784344),
  (1490, 5236132863845663110261954262472610489325573547520856971127085540461108146266903344868610923817465461847518621661512930844964053698444128481906755429446321763161460245343594618334758835246715859621676349965230453353093856804321147710987244056470022804768732546965432176530418207349893382584936814818280329376705563307786499620155376437292958274806954334746485231324602692212071353162590092137809294027364056979858791904244802023215812957084585270648097744129588808355922667036890173389594713920971906656230444026762012742672535203635742788810038402462534770967234550629657888376),
  (990, 4063771353393508692168786005429592997653515626889867798609180668797979175332370797095776292664250889994990328410456461750457853099183508386028891650241759450595106761588168499588336920676405019287239198895053469869650601845628160520624258992638105885255544684095470312880461614290075910179433788341666012115856194602773010441659457448633414312122780562768208158745840176391327126785787772570479423467939448344096390200944325952583127714758191779281863619723661737670956292434199939428039857119791406354566889944717889595811921029917813343380255399713062745193497319945593426632),
  (2170, 3489822432532864349738299799429555578122083919805833321995327753375810368093538658524906901812536986057676881103060989494048669321574082377951410390821915923546390568312387428910481104955678062980821976613613277203949755042614968930397598279403111917826565493618094799672934401362824850999363703103262452846850017354102576656430904332003641664220909889514024693416280814347628359354169195960979770440795276270753585803837578799974651362264227351349408494261043804827499202983585173323213638081357115551645916992687982698934797052352883908658311064460214437576792147957800008232),
  (1670, 4370440513426755663168979171884132980335797750660354748595599420003855114832681864398906439136362852849257581808148968089527022537841677170128833398268418795870304839428899625007812491358451936778925320663607369483884595312214204464285959814319344164779146235517233407008105527865023220096040334673945760498650916317630278337852353727535646676713795247705807825689087675493337200342992557216889631726602196153983177198214928766233106652400003580108486725150928497565320865413306941594786840654543447449333732352790271651230360667058831615349510671750966466651882536919968322456)]
def rows2 : List (ℕ × ℕ) := [
  (2070, 4833138149192366666751716914212425263199980848957440050858938959951626056064027946953357087116061001859918062993683389871248409835631604908485575964479577523878712519215124128432463113036988636236668517779726218359491501738897011979841835118632994865901184084095746956815293635679979926451303054835676632775180509273931064270060942375515085968657154323210068354925778189716392387738930238754176867421279476786731358000980346369636739007707109438608659691150975834187698757919517372236934205631020298510280814281295751143746877746021577934992276284942985718016104382007475960256),
  (1070, 5170672680281012109245919292361455884757882152049575750653099237294906434991665111384363054943667297996474298057055493414801380167692625902274989199253172554673006311515466560137922391981452000286159325467152909692170028588802458499658487420906191226973233384833520850559916658842387169779416916265729680414904893203443349871338157060196168067318551052795564909008055346737300732382709782712932866684000596261544988973580731213979985548106948862013689856173922188889911448582754505333819670065693407998814980783840427912067974253551577772216129810092964326773035682484881835536),
  (1470, 5200524140615878914835963272078277421442400528499647053429909719825920770858838070863784702681032426768970312630619366059677689770478640739830253910893531128919480766892156367155293700264954655312811984413250192848165700400360456933095010587051202699310155291907280555186521052994721018521444569270358639555132396344240868939549588438721977670151219199585765594193114875206849766039435145696037745416028153608351860353047775734787584701279783663273917931117198810401934320617422176120906117087168596221331138576172071494757154845264215308010211157324352386528136525649432056624),
  (970, 5215449870845698316233244877595212127275167585806005615169977899604526253311752894746295434320982134696583159534048551844014219016281413025664434928498709821377259613325452698935915792061529586099663982164706276601882366320123606103674924070524970482765902239367175130231441345790741762368767382589306432917107275028340421410241952249918938030547942103453888606947124685537057465998128140556551253922043584572282987276535331015520119103299881669084760651668711646862545992936781163491904301399212372908500256257586181614864282763476369992306905093847547060079975334645606539136),
  (2926, 623598223319711498881047879650081607807556450102008635961462661232560619521755410424468130406863785444964254173229194353753399876104184649142434237027466174701025819319608652168165361295218552281363482145245847967485235349618606635772100207703947153367567000181526495247664884936268246712088540235936054647672221787488102022672724805180939192081641561855621616076365501581412409323553968306430374124674729275034841699289190663802666621590045297005110088618735129921721191588088550175994784794291237347814566168424465433161055007828402533381055185260019525462138635808528141223),
  (2426, 5127851954416608193819679453658403516468788694263709271034439770345620224046065475688983043247509272342681881154095430665522070771992305098021307356339060789570352799960140998058385558226384713440212500134760180477112713133827326516026445764459618338262320545079910013039865710566313450687558556090335679403081131619195279493230243153444581113320020574962881475614408085455718239702598373212363473885671714660193449007846822626823600012387440119798059713595891631076212394585927058025108310535739965476294862983425162489035525855154630209948754240773925540232888728133845953592),
  (2826, 2474388766190785326213240424322769814750554469472109353036386282584377641683918775801024527942431415921027294587914187934302863628372065128629432433003688085434904606369237891921432008956892910567466583504987034668199198906395863744663894912024040387417167536154643991914476803582693813699643542088409217569344709131260585940603789148161788129142121028710435286537754405482307877931565737977763331923009782184987592778851588799104005295249472673763005986765261644182324689871400772059549664611035206491223420766588237836438457483573431974411871115971995192612124463167428594495),
  (1826, 5157703414820859743035907237335054660357073110006747448177077664913114338514055443720503378779729607941175446809660410971561430567387649847081768709990646167768878099789802714788008056092407706577558160625165625876566410414933362839460880606351004432919962703853693403376017032741134783346956446941793364451849631112015995787444027467341253729722545208543298792565791261298069231579223303537491714654934791409196304849665409207043145627954481287400684602425707280814875209940946338451545988813813281839444162054864819132092393742243610984337742435725103419569846783855101298088),
  (2226, 3242880958258438836885480140961336516669643119390634296269173620939496441237334155723701323784192887738364249278692423177485088919880831796232367003484511399101783196509054821307723049355190953033605936074297618213240382122755000263341813526620624131840217170520212388280440279957739889575385002443818637756889216228260613279016297152790476599818804536381522057327068959101177995939269488590978747067037631911050428407404675300144268904597628698391692792603650878797610028402542396142983789563102610130555630579480070850014460967275160598738544918512217178128127400105399744752),
  (1726, 1884643050140115198585370235697665917826343104428879454517097638760052165940255599644646579830383842591672486387261350082182596863254775624021590790943175686957018852285297823160316116243012618987354051761343118668876367686132232255591029291287034972127430029634013360532615500659139962247408455900554109776149002265150199154624607006364658281607618552322026524068281093422952154964611261663381882470335905292578591453075346798793350015413183453093528470149755617657171731158104066372581064506762253764941133596254664444598862713771870336621365596038546507282721325184069374560)]
def rows3 : List (ℕ × ℕ) := [
  (2886, 1459439113690952641644158923546617819588847452590028797309882343427442345279505369873369814072658816358169254646701686235116231586508802585211848842190306869342500567867498218565816143855706815320790086586894379958720137020119433302189377803890845804434098863516789239770527445070443273949262337196598802794726368548761225143387208418124490658236952237971364786720694248593035350171524341003353904436682537965996219182334602540593526906909880799172565497379262453177304136118100194784838538576244227609325148976988627460402322066906254565941684655409696972058856364581323056407),
  (2386, 3480926542432563580083455126445330441348631643945677842599353395766139493585734594079111768012904507917551750830273469700814709891458661927733710938654960249584943927129793092003330674676604864246393551033848363585215860090630020972365687357773018127806300209085758616251653073388254701542973879021766840272500614638135157744568600843085637189415699403760238262662286144704536190821653486724191321433532116288015278685456110797352666797975282325696729764540397458540573754533133276913294361756783949803437545977421529767937318471846324002924376492842705973601581382537596543863),
  (2586, 3116195163989934790049666697621668619108525416093944560823182074453163658378775643737025581006530917605637571672013168689135660280323478874470693263237267180544842554849690338454360401063248229125060336266453151012831608042131185705245972706477197286671396920397375995721233888812682192789210954278449500573816949923199207562229638130441954472168010506639454441111734953174278147912303983462140229911192918374217115714147000794664141775910660539342419105780692677453435749003241217423896774341426267471744172616533929238852060546757261097817942044229284379085747486245629994159),
  (586, 2465798643876034438492530704447600568313060247854856890387555089576432981599987436860816745040190362529773481332391878994598117014126800383122708919425695465965971106646807044467669555026743649266170500634913198372482483909601918333123592726524629230620886128897681335569456228989803584346006491044907133008352106472093392392517946821564501498313174974286716203413371108794068762915346641000332118425994174170703116203223701563399222350429251754119050748375767042158566980676799280669562131750103376322628624088456134790278765920605244280708392927566041457297660757744327461379),
  (1986, 5217406246054255098694580470853042316645281494084428438034584421180079584515879278875285481579174490296342675702335844220676201756281108288919666795318871173771539535244167835020207554031376987542925368372845847390218123663942039130760666784704559100098930330599100857787339261497985798750732835599131987252807075660432412208019393825990753459230508518239708925007826659130967514104985124672836685805722058264954425407798444212413022121748257494553608959346093264636902463999448282126943415229191392692236105750241384448158981790198969240247192953852313554898859625166567442739),
  (486, 1286844250621204519388808342518602667306686834415787948764750933712731459938728571149880110074489765272904048229079650574225417221455345336285054291162309154343837945785042940146712487921243424320883453755197697106805128868111462139075402515617518113897934461529612261876365159359189295018018358683329480000537853297896969217973252998232985945922662917601372131501793154629529973090560592833720059982879725638971733728330873643242904644215415087349303778954029002610735717754842151605029608324911053039186130541943604970454775796488860462805781840727599033999810507614331321675),
  (2766, 989203918521245693085357131222679977857645851199325521752466244278470077969019025109654946842235982554715547345974867914721625018596912664881590468531228804881235962146548111255079777995111184244170794206183214259172103357860849469420017405429786300225879066314722191091698981008350877252601007239262283276123653072512479970515407177629273457407402893723503732084990249717032964314983236330377913311499097575754289131899143608895015382703877982594827691879773297545183558341005153732551544566854784381015230819191820210187915420137508939876608033678480267530169471170453637847),
  (1766, 4361544622714827908443969634841658892815156600959556817746731295107821366963042503100447752682992344436138534599292537071306679859395555064315393736049774611766743480874031325940999417356913850461173182804733410837977763691374950681353394564128837295458657714463597049106106422569397515711403149565668880623515715888323709412802776910859536100150310189331880063808026139215442071832672524805912425317075876960870833178932029095847600192606817637885049640429943726775064954044876561071573304195811756938691262679549029072891468165939888967315022338148729650730175446129779136087),
  (2566, 1511710613389516153230088979106869369694029796667098738133337916856547515863447674454237105888115517822798689976078105448131195511287096418519479280004685073711483549263980735567840543976774826903137997908142897140263235608782725530819271108281232064780727547745739856619787271357886921308958009806129469317751760247172884731739318223123492693624061160378310614321118457267537815319677433455884299468525000463859010964565374987441134982267603890383035655748261129359107299093912616246745973281360156620400040588003951908518084257971761033816882293901859859741249416599767327815),
  (566, 3659857057997557017094896810531464391591447758006199197320728177268747704678020122602787743249605733204459896077483250740332988350674561254803293409665873421901501606984477658392068313370924488196347308527355373351007727369263336186484779825611516526051436593228634222098027250550846395182998846776749294398947379133424873853524104989587274876135553404465454106339681050899061234999897903779863565760800040734983879756889209692116148589628679218871915962455097319024531065038982130577343995070769354796026826176265951320650552505016262319684324163476899653312760073802310316179)]
def rows4 : List (ℕ × ℕ) := [
  (1366, 5202480516317645252648454284461305292263612427405716037007465392855706712900362350960781440493986731882043819875363441201558701672482296401678016046618050099510431736313951103483740131899346081597351918476647930341918478305536258523590740599598847311184218848231095061407435381399050377243118452687812110223034904159829809122498450673233913650887158822006477108774915620526455877947961687283825073443533337709608032179436125469750603911210768051674758518236664127336097466543731351745097397151522755820100570564590088140796915000929706950022825619966124400045612053058483679171),
  (366, 2764313247678109017041485466023501472954016796933302881182369905514476514564504121065163915103828281381028772173743599317964271419140730031409661071144353217549575791609832302121009062270661062743225894695670254883834765366686019592161411383110980659114321347962389759119254887196994491175980388045108060367907697364671690353102194377346345011011396971806536551516313251852523594062325648449390570367256602562098045795480388126787962676028598860423228743503519937251736373531794880865390580362122620557302527849925763146547000478439834671465149062904731236064157139888753661731),
  (2146, 2631010821621708057146143032844458133493748580097978917550571588539430947413798281858040274166249147560129082107561821368373305877346882146464993702876641504205285648456638442499634244318283035610438228760969873513583393506585874664034989576510653249755037190549581058363649639781609293575085782470413137834721107392590216195279274766451842875833766571047766336878693691069544567863920860449745535848988711831110119639020073093240123302543374917161342321746005839347408627803741441847114937728262537634172926803247212763086055096542271277563967930746410293340159211755343797940),
  (1646, 4018252828878115908210981171980029684201493718271352109903274594933348446932675069551132749870401581446750134215551573681830930552148955733932075406530780576911989569759861929650857809919630996594207015482678235842518139138680111597633654918221439767360954072134901202782518703292782476313159313136481200039079609410942886003729122301603176772253574406879670175253051350658432206713043362917664759579752960133370241794899155547960345930251399640413208655494323864337589768065084154132028531367977010391836555255924580840563923899464781808605783452178249962761627051476667234444),
  (1946, 5140821219628465478763699302395753080032329439698974218483427447590622103026165628688962182831302379788250137111301160353568171089698415889994079887553025513565843331571943946866939291063518198014359366520090551587738355493881504092719246079720709332131682554171425021520315907800772043119547651119952164015260736339899912342720350560584770878458860993027985236555351872820778570953999717468656292237116556332948073005223809898516764191132400873884739422929230746930190264902891267046581103855380213052963567970983393068630689529299784761599722995189834464121265981577286564987),
  (446, 4092703233892315101634936115779533561562363522043462643134503437539827005654043731202067526934066582050712452226859390111787206271723378101800687562904848082596406225787274725351903660066304934603853667663688491927319398252847993218596350930693483995986387846011597266826624890116727384874006852253961954307900561105719283807037388560610585096096831400135184250226834225071213839261523537622045550154195489688396908033088807486389521844160529988061125216191430366273371224875045395166657780307746326121579082455368543864659426975323667965704430934978047679727025174528999236571),
  (1346, 5187554786230307713201655564607426453593708165215663264171254319994158844281834251021265631370584650914299276955669803192517702573680200067803910128442590513795936503290161205913894227662722469081944893579950879756685059793738972785965278827270119631869897903783694830790354512316843212240076848795281532618793633989841054779180871283648632247771579067465633121581475162141405574480712556709321971576979654854273114894300129485716992857767538201936469327747584547380460368755717597838318742890245259848047989916883563559398416779047485334178686042087460018022749589369278029596),
  (346, 3107605041646846224179063281327841559685053250041318749466177560206654190054137081560567832837039688736149406886460669098412294509492491302459367708996623762365205408288467035840151187694465363162355638824416014646381797162924223405014521389794837265208471933516240889032006083358167692342065317467748953297742698774990679271937463540646363799973665970976837565726064241815296250145966089196222237370507608090863613367960202867464329681400208736939689469715486558029313343694820919572738267139271907594902338106370589980408407466757965733254502320916133377717407081486659258987),
  (2902, 1518160253062789910486196492335504533096712529226337489155734045013080156821837094753298882540973623519339725097872695582944000344527009493466327052089814183864662687929109589675456441139903668173800899973003254726802999874266440658562623509586049193568540116939467882779649727822091845884942501604677519509336657092565988830126097798726053182759419082060281436720916437737121200498467817310638162669062030064570365687160587236682062454688578163565555500251784361507775310152603429899253341951782374178731049281172691774976408177447534987524429030165119935144683425147017687503),
  (2402, 5142777684448343055489848298584834108762386288943463544459924700609497272424529668421075631773899438231426052044422126248397456229258841092685142150561379004854994542905176548319539258320126396051210155279698997838272725975892195323491108206490873529633006740977438318154252521881847253998685270375066553092280609337774626197239725169256498305776876469214664435897183252226222040490781107339220022524009877213103259626795245644645955618156986346103908350631202372689100711084292076729447687211456662970829457554129482245147985167278848187140861256380551335680552499186214170671)]
def rows5 : List (ℕ × ℕ) := [
  (2702, 3668447181007576535953315405794764701276352973651660829483050953756923447947402737800630830730384279536103505084377247999963043345076413145463083990888267567234989542520805728611573756446692938280183094205822229045592602958167439840998549746789760370424128041560852714326667204978069606720606259105627526201369459152345960571155889693250532932217441074765996046909835199556676120972525686079391418017528313898865893935496229827546576449404211215729324732239553583574390707963127916397232348998669043844619550739225181438913626959028970173125532488756802888511984895233450209639),
  (1202, 5125895401290441045391266076204000627228696522866776339268398679280758687195450993660829458981667318133452158445650108567821155727369490429176949998563713764789432243462145120943122773060667946408147799246466409095362374050788793000857630446674269834846084765452878989834888905245847983249606138115069969107964703473816366333967662467069360908179916013160892935087154501220897818943112529810646321487399393610913047490367102363880167921797848559053280054408290600057113072003918986027539494800535454882063952103861479502410550531660022055707376155002695851409597359237952014751),
  (2102, 4735507045426038184078213668788201368119109063246047177902471360266424199845135482226281104423703988333948570817613632421267813954503010659419870702638716876528760731351990525793722413655940303064688632539874573422340603096985500949147280005825977657873710054980610896526795603003171474537416728048767190134129843281517436968826080068506136410150348494332580639288660704052277782962732139858279696292591028591773804741740642556396125274579647163674916995754985658156369632870780571072997005213016626309764308722750311784653712042258503412613338142767486088054467175515296639952),
  (1102, 839072345069946646426692073214123427120614087412899769060000579331485057625643825489415884438961077149484668919997013449962339897555988099473768517375246981428060583599351551149228384811906408297740681832273277040299195677073316445531535402313145932571555562557362810957398042099813548131175894332050486120851973439581190817458320889680115127844780632184937872444870164302926419432049658854048735604337197250156354941014556314391330896280824266148949579863530090189421513957103624460694682808349642000121259525284059100262976673846369267255245091758389075849292595326998332736),
  (2882, 2160055099739118486367113826311688519174615835141787745918015331901736812562946172340128070012383517969330361571131312224716926044110540040409377968141355192527989595053884714153482404173713276707797252051271150941438199855796257153082217839383839299544305012241475269764577018568659932176401407726870718998156128344525584517330776841408945095409037453065486187413421264850737434937709694639302665442861372324623089576447147980797948651214626318114632531886932708480413463639100299172443050665297772944477235538791058975126060034751014671586853360611213475818709284052109180551),
  (2382, 4824242259130296856749582216739657926673031042497980540614882046495818263693560784142234613920148803252618533696596623062160528166489779619841619982995119009390286676371519969995856213457033187403322589160191686002655702191401236102370115257814768355908891241341880380530576743401952348357148184973048378964099166581985356320003374730084258450029270252834589910831350502420441009479580767436068716433814912502749928312966694802914861159113507016121793330326467657019403130108876379599405199799831728869671702003042364932437745764731187797304310182382361586565493803214380154087),
  (2582, 4101293355543840398874206524743088706430304287352670627404426638690673295969608123559533967928051469674858420811999623729885171862745552548067894276852004276638272747586223944507128377824641005140597607344617828467319713562505117187139957825233253367583448226788776078917218792998874119884825791743946448857877928849891182501635825663227292301421496969765107407070350010074956134786279378657807673757359212785764665769409083378475372512235275117860555027866180811613378370637525895186529450860012961829244812757064421289709906697257829322035897223028134492132657202608873455135),
  (582, 615008101737989062072874057849463529151434874238163595192008018588132597817535812570792466161868297644395697756780314600617626471914441378090363200188499122194016547712315720506024424535217677748850318845840172023713532965327924378807452258095409653327825028574335694175498108470900240435083389860896684623337378871735702518380619678655878704356193513632336248755461900515408239793997960851717148863926481271644893459910689828918353476395002957601983789980797196537446266649056002818072082288941930385472519878350880262201081578349443081875784332501732798467466264932257906099),
  (1982, 5172629055343950009113442153855720476722557035606285204708645321466005308751628769546409020447499244169001916883629647998916337526530362749447265066995066614919359604895639998888434500778538590899886807230495935710303948447484178289017842776249918110352189503555970699022419768737645736587631347047794281508125571555693415667788554312930188248810470120923840688301647837247984573972653808254838321714964267778188114226402632728314069527630841921954913406873412279036180623559608535069518554671986972828051817167002809930521793909018192975786208397480477827482883730234942038795),
  (482, 213118996525980850950686637908926997771031796475837782366043561492303389167648574899254946507788744820032550072132764323256208313107891534987834378441791329079124455050306561999503770810098419066569553228396481065406317114021354735503592144829715306857606014058208749620958163150848548025203310518614192190257071531842585247506922102102597166226426534327496185928022566095228639279004995125749844226340354119375564540630824117984035813936212221935695518271140208707437184077939451705664946312343864411522473175310141633495651409970286905790200683358134312603614920715275727099)]
def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5
end Arxiv.«2603.22010».Five

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
namespace Arxiv.«2603.22010».Five

def every3 (f : Dim → Bool) := f 0 && f 1 && f 2
def axisMap (n : ℕ) (i : Dim) : Dim := ⟨n / 3 ^ i.val % 3, Nat.mod_lt _ (by decide)⟩
def axisOK (d : Dim → Dim) : Bool := every3 fun i => every3 fun j => d i != d j || i == j
def oriented (p q : Rank) (b : Bool) : Bool :=
  every5 fun i => p i == (if b then (q i).rev else q i)
def normal (y z : ℕ) : Dim → Rank := ![id, digit y, digit z]
def matchesRoot (y z : ℕ) (t : ℕ × ℕ × Tree) (e : Rank) (d : Dim → Dim) (f : ℕ) : Bool :=
  valid e && axisOK d && every3 fun k =>
    oriented (normal y z (d k) ∘ e) (ranks t k) (f / 2^k.val % 2 == 1)

/-- Use the two short indices in the witness to select a certified class. -/
def groups := [part0, part1, part2, part3, part4, part5, part6, part7,
  part8, part9, part10, part11, part12, part13]

def lookupRoot (i : ℕ) : Option (ℕ × ℕ × Tree) := do
  let g ← groups[i / 28]?
  g[i % 28]?

lemma lookup_mem {i : ℕ} {t : ℕ × ℕ × Tree} (h : lookupRoot i = some t) : t ∈ cert := by
  have he : cert = groups.flatten := by
    simp only [cert,groups,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  rw [he, List.mem_flatten]
  unfold lookupRoot at h
  cases hg : groups[i / 28]? with
  | none => simp [hg] at h
  | some g =>
    refine ⟨g,List.mem_of_getElem? hg,List.mem_of_getElem? (i := i % 28) ?_⟩
    simpa [hg] using h

def hit (y z w : ℕ) : Bool :=
  match lookupRoot (w / 8 / 3125 / 27) with
  | none => false
  | some t => matchesRoot y z t (digit (w / 8 % 3125)) (axisMap (w / 8 / 3125 % 27)) (w % 8)

def rowTest (y : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | z :: zs, w => hit y z (w % 4294967296) && rowTest y zs (w / 4294967296)

def rowOK (r : ℕ × ℕ) := rowTest r.1 keys r.2
end Arxiv.«2603.22010».Five

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
namespace Arxiv.«2603.22010».Five

/-- Agreement of rankings up to reflection of that coordinate. -/
def Along (p q : Rank) : Prop :=
  (∀ i, p i = q i) ∨ (∀ i, p i = (q i).rev)

lemma Along.trans_comp {p q r : Rank} (e : Rank) (h : Along p q) (g : Along (q ∘ e) r) :
    Along (p ∘ e) r := by
  rcases h with h | h <;> rcases g with g | g
  · exact Or.inl fun i => (h (e i)).trans (g i)
  · exact Or.inr fun i => (h (e i)).trans (g i)
  · exact Or.inr fun i => (h (e i)).trans (congrArg Fin.rev (g i))
  · exact Or.inl fun i => (h (e i)).trans ((congrArg Fin.rev (g i)).trans (Fin.rev_rev _))

def keyRanks := keys.map digit ++ keys.map (fun y => Fin.rev ∘ digit y)
def encode (p : Rank) : ℕ :=
  (p 0).val + 5*((p 1).val + 5*((p 2).val + 5*((p 3).val + 5*(p 4).val)))

theorem keyValid : keyRanks.all valid = true := by decide +kernel
theorem keyDistinct : (keyRanks.map encode).Nodup := by decide +kernel

/-- There are 120 distinct permutations in the expanded list. -/
theorem representative (p : Equiv.Perm Label) : ∃ y ∈ keys, Along p (digit y) := by
  classical
  let lift : {q // q ∈ keyRanks} → Equiv.Perm Label := fun q =>
    Equiv.ofBijective q.val (Finite.injective_iff_bijective.mp
      (valid_inj (List.all_eq_true.mp keyValid _ q.property)))
  let ps := keyRanks.attach.map lift
  have hn : ps.Nodup := by
    apply List.Nodup.of_map (fun e : Equiv.Perm Label => encode e)
    rw [show ps = keyRanks.attach.map lift from rfl, List.map_map]
    change (keyRanks.attach.map (fun q => encode q.val)).Nodup
    rw [List.attach_map_val]
    exact keyDistinct
  have hall : ps.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hn, Fintype.card_perm, Fintype.card_fin]
    change (keyRanks.attach.map lift).length = _
    rw [List.length_map,List.length_attach]
    decide +kernel
  have hp : p ∈ ps := List.mem_toFinset.mp (hall.symm ▸ Finset.mem_univ p)
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  rcases List.mem_append.mp q.property with h | h
  · obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    exact ⟨y,hy,Or.inl fun i => congrFun he.symm i⟩
  · obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    exact ⟨y,hy,Or.inr fun i => congrFun he.symm i⟩

lemma every3_true {f : Dim → Bool} (h : every3 f = true) (i : Dim) : f i = true := by
  simp only [every3, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

lemma axis_inj {p : Dim → Dim} (h : axisOK p = true) : Function.Injective p := by
  intro a b hab
  have ht := every3_true (every3_true h a) b
  simpa [hab] using ht

lemma oriented_sound {p q : Rank} {f : Bool} (h : oriented p q f = true) : Along p q := by
  cases f
  · exact Or.inl fun i => eq_of_beq (every5_true h i)
  · exact Or.inr fun i => eq_of_beq (every5_true h i)

lemma hit_sound {y z w : ℕ} (h : hit y z w = true) :
    ∃ t ∈ cert, ∃ e : Equiv.Perm Label, ∃ d : Equiv.Perm Dim,
      ∀ k, Along (normal y z (d k) ∘ e) (ranks t k) := by
  unfold hit at h
  split at h
  · contradiction
  next t ht =>
    simp only [matchesRoot, Bool.and_eq_true] at h
    refine ⟨t,lookup_mem ht,
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (valid_inj h.1.1)),
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (axis_inj h.1.2)),fun k => ?_⟩
    exact oriented_sound (every3_true h.2 k)

lemma row_sound {y w : ℕ} {zs : List ℕ} (h : rowTest y zs w = true) :
    ∀ z ∈ zs, ∃ u, hit y z u = true := by
  induction zs generalizing w with
  | nil => simp
  | cons z zs ih =>
    rw [rowTest,Bool.and_eq_true] at h
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hm
    · exact ⟨_,h.1⟩
    · exact ih h.2 k hm

lemma covers_of_rows (h : rows.all rowOK = true) : Covers cert := by
  intro a
  let s := (a 0).symm
  obtain ⟨y,hy,ey⟩ := representative (s.trans (a 1))
  obtain ⟨z,hz,ez⟩ := representative (s.trans (a 2))
  have eqs (j : Dim) : Along (a j ∘ s) (normal y z j) := by
    fin_cases j
    · exact Or.inl fun i => (a 0).apply_symm_apply i
    · exact ey
    · exact ez
  have hkeys : rows.map Prod.fst = keys := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (hkeys.symm ▸ hy : y ∈ rows.map Prod.fst)
  obtain ⟨w,hw⟩ := row_sound (List.all_eq_true.mp h _ hr) z hz
  obtain ⟨t,ht,e,d,he⟩ := hit_sound hw
  exact ⟨t,ht,e.trans s,d,fun k => Along.trans_comp e (eqs (d k)) (he k)⟩
end Arxiv.«2603.22010».Five

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 40000000
namespace Arxiv.«2603.22010».Five

theorem covered0 : rows0.all rowOK = true := by decide +kernel
theorem covered1 : rows1.all rowOK = true := by decide +kernel
theorem covered2 : rows2.all rowOK = true := by decide +kernel
theorem covered3 : rows3.all rowOK = true := by decide +kernel
theorem covered4 : rows4.all rowOK = true := by decide +kernel
theorem covered5 : rows5.all rowOK = true := by decide +kernel

theorem covers_cert : Covers cert := by
  apply covers_of_rows
  simp only [rows,List.all_append,covered0,covered1,covered2,covered3,covered4,covered5,Bool.and_self]
end Arxiv.«2603.22010».Five

namespace Arxiv.«2603.22010»
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem bollobas_meir_three_of_card_le_five
    (X : Finset Point3)
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hcard : X.card ≤ 5) :
    ∃ σ : Fin X.card ≃ X, tourSum 3 (fun i => (σ i).1) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) := by
  by_cases h : X.card = 5
  swap
  · exact bollobas_meir_three_of_card_le_four X hX (by omega)
  let s : Fin X.card ≃ X := (Finset.equivFin X).symm
  rw [h] at s ⊢
  obtain ⟨p,hp⟩ := Five.reduce Five.cert Five.covers_cert Five.checked (fun i => (s i).1)
    (fun i k => hX (s i).1 (s i).2 k)
  refine ⟨p.trans s, ?_⟩
  have hpow : (2 : ℝ) ^ ((7 : ℝ) / 2) = 8 * √2 := by
    rw [Real.rpow_div_two_eq_sqrt (r := (7 : ℝ)) (by norm_num),
      show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
    rw [show (√(2 : ℝ)) ^ 7 = ((√(2 : ℝ)) ^ 2) ^ 3 * √2 by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hpow,tourSum]
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) * √2 by positivity)
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun i _ => bm_cubic_majorant
    (edge_sq_nonneg (fun i => (s (p i)).1) i (finRotate 5 i))))
  apply hp.trans
  linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
end Arxiv.«2603.22010»
