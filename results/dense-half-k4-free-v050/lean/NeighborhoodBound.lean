import FractionalRounding
import Mathlib.Tactic.FieldSimp

/-!
# A universal two-sided bound from nested neighborhoods

Work with arbitrary nonnegative weights of total mass one. Split twice at
a vertex of maximum weighted degree. The first neighborhood is triangle-free
and the second is independent. Two choices for the remaining mass suffice.
-/
namespace Game7.Round4

open Arxiv.«2611.07082» Game7.Round3
open scoped Classical

variable {n : ℕ}

private noncomputable def mass (x : Fin n → ℝ) : ℝ := ∑ i, x i

private noncomputable def wd (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if G.Adj i j then x j else 0

private noncomputable def cross (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * wd G y i

private lemma mass_add (x y : Fin n → ℝ) : mass (x + y) = mass x + mass y := by
  simp only [mass, Pi.add_apply, Finset.sum_add_distrib]

private lemma mass_scale (a : ℝ) (x : Fin n → ℝ) : mass (a • x) = a * mass x := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma mass_nn {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ mass x :=
  Finset.sum_nonneg fun i _ => hx i

private lemma cross_eq (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cross G x y = ∑ i, ∑ j, if G.Adj i j then x i * y j else 0 := by
  simp only [cross, wd, Finset.mul_sum, mul_ite, mul_zero]

private lemma cross_symm (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cross G x y = cross G y x := by
  rw [cross_eq, cross_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.adj_comm j i, mul_comm]

private lemma cross_add (G : SimpleGraph (Fin n)) (x y z : Fin n → ℝ) :
    cross G (x + y) z = cross G x z + cross G y z := by
  simp only [cross, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma cross_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x y : Fin n → ℝ) :
    cross G (a • x) y = a * cross G x y := by
  simp only [cross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma cross_self (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    cross G x x = 2 * edgeSum G x := by
  let P := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let f := fun p : Fin n × Fin n => s(p.1, p.2)
  have hmap : ∀ p ∈ P, f p ∈ G.edgeFinset := by
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := G)).mpr
      (Finset.mem_filter.mp hp).2)
  have he : cross G x x = ∑ p ∈ P, x p.1 * x p.2 := by
    unfold P
    rw [Finset.sum_filter, Fintype.sum_prod_type, cross_eq]
  rw [he, ← Finset.sum_fiberwise_of_maps_to hmap, edgeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he'
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij := (SimpleGraph.mem_edgeSet (G := G)).mp (SimpleGraph.mem_edgeFinset.mp he')
    have hf : P.filter (fun p => f p = s(i, j)) = {(i, j), (j, i)} := by
      ext ⟨a, b⟩
      simp only [P, f, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · exact And.right
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hij, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hij.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hne : (i, j) ≠ (j, i) := fun h => hij.ne (congrArg Prod.fst h)
    rw [hf, Finset.sum_pair hne, Sym2.map_mk, Sym2.mul_mk]
    dsimp
    ring

private lemma cost_add (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    edgeSum G (x + y) = edgeSum G x + edgeSum G y + cross G x y := by
  have ht := cross_add G x y (x + y)
  rw [cross_self, cross_symm G x, cross_add, cross_symm G y (x + y), cross_add,
    cross_self, cross_self, cross_symm G y x] at ht
  linarith only [ht]

private lemma cost_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x : Fin n → ℝ) :
    edgeSum G (a • x) = a ^ 2 * edgeSum G x := by
  have ht := cross_scale G a x (a • x)
  rw [cross_self, cross_symm, cross_scale, cross_self] at ht
  linarith only [ht]

private lemma cross_bound (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cross G x y ∧ cross G x y ≤ mass x * mass y := by
  rw [cross_eq, mass, mass, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (hx i) (hy j)
    · exact le_rfl
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (hx i) (hy j)

private lemma cost_nn (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) : 0 ≤ edgeSum G x := by
  have h := (cross_bound G hx hx).1
  rw [cross_self] at h
  linarith only [h]

private lemma indep_cost (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hi : G.CliqueFreeOn (Function.support x) 2) : edgeSum G x = 0 := by
  unfold edgeSum
  refine Finset.sum_eq_zero ?_
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij := (SimpleGraph.mem_edgeSet (G := G)).mp (SimpleGraph.mem_edgeFinset.mp he)
    rw [Sym2.map_mk, Sym2.mul_mk]
    by_cases hi' : x i = 0
    · exact mul_eq_zero.mpr (Or.inl hi')
    by_cases hj : x j = 0
    · exact mul_eq_zero.mpr (Or.inr hj)
    have hp := (G.cliqueFreeOn_two).mp hi
    exact (hp (show i ∈ Function.support x from hi') (show j ∈ Function.support x from hj) hij.ne hij).elim

/-- Choose a maximum weighted degree vertex in the support. Its neighborhood
loses one from the forbidden clique size. The last inequality sums weighted
degrees only on the complementary side. -/
private lemma split_max (G : SimpleGraph (Fin n)) {w : Fin n → ℝ} {k : ℕ} (hk : 0 < k)
    (hw : 0 ≤ w) (hfree : G.CliqueFreeOn (Function.support w) (k + 1)) :
    ∃ x y : Fin n → ℝ, 0 ≤ x ∧ 0 ≤ y ∧ w = x + y ∧ G.CliqueFreeOn (Function.support x) k ∧
      2 * edgeSum G w ≤ mass x * mass w ∧ cross G x y + 2 * edgeSum G y ≤ mass x * mass y := by
  let S := Finset.univ.filter fun i => w i ≠ 0
  have hS (i) : i ∈ S ↔ w i ≠ 0 := by simp [S]
  by_cases hn : S.Nonempty
  · obtain ⟨v, hv, hmax⟩ := S.exists_max_image (wd G w) hn
    let x := fun i => if G.Adj v i then w i else 0
    let y := fun i => if G.Adj v i then 0 else w i
    have hx : 0 ≤ x := by
      intro i
      change 0 ≤ if G.Adj v i then w i else 0
      split
      · exact hw i
      · exact le_rfl
    have hy : 0 ≤ y := by
      intro i
      change 0 ≤ if G.Adj v i then 0 else w i
      split
      · exact le_rfl
      · exact hw i
    have hw' : w = x + y := by
      funext i
      by_cases h : G.Adj v i <;> simp [x, y, h]
    have hb (z : Fin n → ℝ) (hz : 0 ≤ z) (hle : z ≤ w) :
        cross G z w ≤ mass x * mass z := by
      rw [cross, mass, mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases ht : z i = 0
      · simp [ht]
      have hpos : 0 < z i := lt_of_le_of_ne (hz i) (Ne.symm ht)
      have hwi := lt_of_lt_of_le hpos (hle i)
      rw [mul_comm (z i)]
      exact mul_le_mul_of_nonneg_right (hmax i ((hS i).mpr hwi.ne')) hpos.le
    refine ⟨x, y, hx, hy, hw', ?_, ?_, ?_⟩
    · refine SimpleGraph.CliqueFreeOn.subset G ?_ (hfree.of_succ G (a := v) ((hS v).mp hv))
      intro i hi
      change x i ≠ 0 at hi
      by_cases h : G.Adj v i
      · exact ⟨by simpa [x, h] using hi, h⟩
      · exact (hi (by simp [x, h])).elim
    · rw [← cross_self]
      exact hb w hw le_rfl
    · have ht := hb y hy (by rw [hw']; exact fun i => le_add_of_nonneg_left (hx i))
      rw [hw', cross_symm, cross_add, cross_self] at ht
      exact ht
  · have hw0 : w = 0 := funext fun i => by
      by_contra h
      exact hn ⟨i, (hS i).mpr h⟩
    subst w
    refine ⟨0, 0, le_rfl, le_rfl, by simp, ?_, ?_, ?_⟩
    · simpa using (SimpleGraph.cliqueFreeOn_empty (G := G) (n := k)).mpr hk.ne'
    · rw [← cross_self]; simp [cross, mass]
    · rw [← cross_self]; simp [cross, mass]

/-- Weighted Mantel on the support. -/
private lemma weighted_mantel (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : 0 ≤ w) (hfree : G.CliqueFreeOn (Function.support w) 3) :
    edgeSum G w ≤ mass w ^ 2 / 4 := by
  obtain ⟨x, y, _, hy, hxy, hi, _, hb⟩ := split_max G (k := 2) (by decide) hw hfree
  rw [hxy, cost_add, indep_cost G hi, mass_add]
  linarith only [hb, cost_nn G hy, sq_nonneg (mass x - mass y)]

/-- Weighted Turán for the complementary part of a maximum neighborhood. -/
private lemma weighted_turan (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : 0 ≤ w) (hfree : G.CliqueFree 4) :
    edgeSum G w ≤ mass w ^ 2 / 3 := by
  obtain ⟨x, y, hx, hy, hxy, hi, _, hb⟩ :=
    split_max G (k := 3) (by decide) hw (hfree.cliqueFreeOn G)
  rw [hxy, cost_add, mass_add]
  linarith only [weighted_mantel G hx hi, hb, cost_nn G hy, sq_nonneg (mass x - 2 * mass y)]

/-! ### Scalar estimates for the two choices

Here c is the mass outside the maximum neighborhood, r = 1/2 − c is the
mass we still need, and b is the mass left inside the neighborhood after
removing the independent part. The variables s and z count edges inside
the remaining and outside parts respectively. -/

private noncomputable def slack (c : ℝ) : ℝ := 1 / 27 - (3 * c - 1) ^ 2 / 12

private noncomputable def budget (c z : ℝ) : ℝ :=
  (1 - c) * (2 / 27 - (1 / 2 - c) * c) - c * z

private noncomputable def offset (c : ℝ) : ℝ := (8 * c ^ 2 - 8 * c + 1) / 32

private lemma offset_nonpos {c : ℝ} (hl : 1 / 5 ≤ c) (hu : c ≤ 1 / 2) : offset c ≤ 0 := by
  unfold offset
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 4 / 5 - c by linarith only [hu])]

private lemma complete_square (c b : ℝ) :
    b * (1 / 2 - c - b) - (b - (1 - c) / 2) ^ 2 ≤ offset c := by
  unfold offset
  linarith only [sq_nonneg (b - (3 / 8 - c / 2))]

private lemma low_budget {c z : ℝ} (hc : c ≤ 1 / 4) (hz : 0 ≤ z) :
    (1 / 2 - c) * (slack c - z) ≤ budget c z := by
  let t := 1 / 4 - c
  have ht : 0 ≤ t := sub_nonneg.mpr hc
  have h : 0 ≤ (12096 * t ^ 3 + 7344 * t ^ 2 + 76 * t + 5) / 6912 + 2 * t * z := by
    positivity
  unfold slack budget
  unfold t at h
  linarith only [h]

private lemma high_budget {c z : ℝ} (hc : 1 / 3 ≤ c) (hu : c ≤ 1 / 2) :
    c * (slack c - z) ≤ budget c z := by
  let t := c - 1 / 3
  have ht : 0 ≤ t := sub_nonneg.mpr hc
  have h : 0 ≤ 1 / 18 + 3 * t / 4 - t ^ 2 / 4 := by
    linarith only [mul_nonneg ht (show 0 ≤ 1 / 6 - t by unfold t; linarith only [hu]), ht]
  have h' := mul_nonneg ht h
  unfold slack budget
  unfold t at h'
  linarith only [h']

set_option maxHeartbeats 1000000 in
/-- When the remaining part has mass at least r, complete a square in b.
This uses just the maximum-degree constraint inside the neighborhood. -/
private lemma middle_large {c b : ℝ} (hc : c ≤ 1 / 3) :
    (1 / 2 - c) ^ 2 * (slack c - c ^ 2 / 3 - (b - (1 - c) / 2) ^ 2) ≤
      b * budget c (c ^ 2 / 3) := by
  let t := 1 / 3 - c
  let r := 1 / 2 - c
  have ht : 0 ≤ t := sub_nonneg.mpr hc
  have hr : 0 < r := by unfold r; linarith only [hc]
  have he :
      4 * r ^ 2 * (b * budget c (c ^ 2 / 3) -
        r ^ 2 * (slack c - c ^ 2 / 3 - (b - (1 - c) / 2) ^ 2)) =
      (2 * r ^ 2 * (b - (1 - c) / 2) + budget c (c ^ 2 / 3)) ^ 2 +
      t ^ 2 * (60912 * t ^ 4 + 53136 * t ^ 3 + 12708 * t ^ 2 + 1116 * t + 23) / 11664 := by
    unfold r t budget slack
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * r ^ 2 by positivity)
  rw [he]
  positivity

private lemma middle_small {c : ℝ} (hl : 1 / 4 ≤ c) (hu : c ≤ 1 / 3) :
    (1 / 2 - c) * (slack c - c ^ 2 / 3 + offset c) ≤ budget c (c ^ 2 / 3) := by
  let t := 1 / 3 - c
  have ht : 0 ≤ t := sub_nonneg.mpr hu
  have h : 0 ≤ (3744 * t ^ 3 - 14 * t + 7) / 1728 := by
    have ht' : t ≤ 1 / 12 := by unfold t; linarith only [hl]
    linarith only [ht', show 0 ≤ t ^ 3 by positivity]
  unfold t at h
  unfold slack offset budget
  linarith only [h]

/-- Either the bound by r times the entire slack suffices, or c lies
in the short interval where the independent bound on z is needed. -/
private lemma budget_cases {c z : ℝ} (hc : c < 1 / 2) (hz : 0 ≤ z)
    (hs : z ≤ slack c) :
    (1 / 2 - c) * (slack c - z) ≤ budget c z ∨ 1 / 4 ≤ c ∧ c ≤ 1 / 3 := by
  rcases le_total c (1 / 4) with h | h
  · exact Or.inl (low_budget h hz)
  rcases le_total c (1 / 3) with h' | h'
  · exact Or.inr ⟨h, h'⟩
  exact Or.inl (le_trans (mul_le_mul_of_nonneg_right
    (show 1 / 2 - c ≤ c by linarith only [h]) (sub_nonneg.mpr hs)) (high_budget h' hc.le))

private lemma large_cost {c b s z : ℝ} (hc : c < 1 / 2) (hb : 1 / 2 - c ≤ b)
    (hs : 0 ≤ s) (hz : 0 ≤ z) (hz' : z ≤ c ^ 2 / 3)
    (ht : s + (b - (1 - c) / 2) ^ 2 + z ≤ slack c) :
    (1 / 2 - c) ^ 2 * s ≤ b * budget c z := by
  have he : s ≤ slack c - z := by linarith only [ht, sq_nonneg (b - (1 - c) / 2)]
  have hr : 0 ≤ 1 / 2 - c := sub_nonneg.mpr hc.le
  have hb' := hr.trans hb
  rcases budget_cases hc hz (by linarith only [hs, he]) with h | ⟨hl, hu⟩
  · calc
      _ = (1 / 2 - c) * ((1 / 2 - c) * s) := by ring
      _ ≤ b * ((1 / 2 - c) * s) := mul_le_mul_of_nonneg_right hb (mul_nonneg hr hs)
      _ ≤ b * budget c z :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he hr).trans h) hb'
  · have hk : (1 / 2 - c) ^ 2 ≤ b * c := by
      rw [sq]
      exact mul_le_mul hb (by linarith only [hl]) hr hb'
    have ht' := mul_le_mul_of_nonneg_left ht (sq_nonneg (1 / 2 - c))
    have h' := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hz')
    have hm := middle_large (b := b) hu
    unfold budget at hm ⊢
    linarith only [ht', h', hm]

private lemma small_cost {c b s z : ℝ} (hlo : 1 / 5 ≤ c) (hc : c < 1 / 2)
    (hs : 0 ≤ s) (hz : 0 ≤ z) (hz' : z ≤ c ^ 2 / 3)
    (ht : s + (b - (1 - c) / 2) ^ 2 + z ≤ slack c) :
    (1 / 2 - c) * (s + b * (1 / 2 - c - b)) ≤ budget c z := by
  have he : s + b * (1 / 2 - c - b) ≤ slack c - z + offset c := by
    linarith only [ht, complete_square c b]
  have hr : 0 ≤ 1 / 2 - c := sub_nonneg.mpr hc.le
  refine (mul_le_mul_of_nonneg_left he hr).trans ?_
  have hsk : z ≤ slack c := by linarith only [ht, hs, sq_nonneg (b - (1 - c) / 2)]
  rcases budget_cases hc hz hsk with h | ⟨hl, hu⟩
  · exact (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right (offset_nonpos hlo hc.le)) hr).trans h
  · have hm := middle_small hl hu
    have hx := mul_nonneg (show 0 ≤ c - (1 / 2 - c) by linarith only [hl]) (sub_nonneg.mpr hz')
    unfold budget at hm ⊢
    linarith only [hm, hx]

/-- Cost of taking the entire outside part and proportions α and β of
the independent and remaining parts of the triangle-free neighborhood. -/
private noncomputable def price (z u v s t α β : ℝ) : ℝ :=
  z + α * u + β * v + β ^ 2 * s + α * β * t

private lemma first_choice {a c z u v s t : ℝ} (ha : 0 < a) :
    a * price z u v s t ((1 / 2 - c) / a) 0 = a * z + (1 / 2 - c) * u := by
  unfold price
  field_simp
  ring

private lemma second_large {b c z u v s t : ℝ} (hb : 0 < b) :
    b ^ 2 * price z u v s t 0 ((1 / 2 - c) / b) =
      b ^ 2 * z + b * (1 / 2 - c) * v + (1 / 2 - c) ^ 2 * s := by
  unfold price
  field_simp
  ring

private lemma second_small {a b c z u v s t : ℝ} (ha : 0 < a) :
    a * price z u v s t ((1 / 2 - c - b) / a) 1 =
      a * z + (1 / 2 - c - b) * u + a * v + a * s + (1 / 2 - c - b) * t := by
  unfold price
  field_simp

/-- If the all-independent choice fails, the weighted average forces the
other choice to succeed. Clear the denominators before taking the average. -/
private lemma choose_large {a b c z u v s t : ℝ} (hb : 0 < b)
    (h₁ : a * (2 / 27) < a * z + (1 / 2 - c) * u)
    (h₂ : (a + b) * z + (1 / 2 - c) * (u + v) + budget c z ≤ (a + b) * (2 / 27))
    (h₃ : (1 / 2 - c) ^ 2 * s ≤ b * budget c z) :
    price z u v s t 0 ((1 / 2 - c) / b) ≤ 2 / 27 := by
  apply le_of_mul_le_mul_left _ (show 0 < b ^ 2 by positivity)
  rw [second_large hb]
  linarith only [mul_lt_mul_of_pos_left h₁ hb, mul_le_mul_of_nonneg_left h₂ hb.le, h₃]

private lemma choose_small {a b c z u v s t : ℝ} (ha : 0 < a)
    (hr : 0 < 1 / 2 - c) (hb : b ≤ 1 / 2 - c) (ht : t ≤ a * b)
    (h₁ : a * (2 / 27) < a * z + (1 / 2 - c) * u)
    (h₂ : (a + b) * z + (1 / 2 - c) * (u + v) + budget c z ≤ (a + b) * (2 / 27))
    (h₃ : (1 / 2 - c) * (s + b * (1 / 2 - c - b)) ≤ budget c z)
    (hsize : 1 / 2 - c ≤ a + b) :
    price z u v s t ((1 / 2 - c - b) / a) 1 ≤ 2 / 27 := by
  apply le_of_mul_le_mul_left _ ha
  rw [second_small ha]
  apply le_of_mul_le_mul_left _ hr
  have h₄ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hb)
  linarith only [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hsize),
    mul_le_mul_of_nonneg_left h₂ ha.le, mul_le_mul_of_nonneg_left h₃ ha.le,
    mul_le_mul_of_nonneg_left h₄ hr.le]

/-- The high-density regime has enough independent mass. -/
private lemma enough_mass {a c z u v s t : ℝ} (hc : c < 1 / 2) (hz : 0 ≤ z)
    (hdeg : u + v + 2 * z ≤ (1 - c) * c) (hdeg' : 2 * (s + t) ≤ a * (1 - c))
    (hp : 8 / 27 < s + t + u + v + z) : 1 / 2 - c ≤ a := by
  by_contra! h
  have he := mul_lt_mul_of_pos_right h (show 0 < 1 - c by linarith only [hc])
  linarith only [he, hdeg, hdeg', hp, hz, sq_nonneg (c - 1 / 4)]

/-- Three parts with masses a, b, c. The first part is independent. The
other internal costs are s and z, and the three mixed costs are t, u, v. -/
private lemma scalar_cut {a b c z u v s t : ℝ} (hab : a + b = 1 - c)
    (hb : 0 ≤ b) (hc : c < 1 / 2) (hs : 0 ≤ s) (hz : 0 ≤ z) (hz' : z ≤ c ^ 2 / 3)
    (hu : u ≤ a * c) (hdeg : u + v + 2 * z ≤ (1 - c) * c)
    (hdeg' : 2 * (s + t) ≤ a * (1 - c)) (hdeg'' : t + 2 * s ≤ a * b)
    (hp : 8 / 27 < s + t + u + v + z) :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
      α * a + β * b = 1 / 2 - c ∧ price z u v s t α β ≤ 2 / 27 := by
  have hr := sub_pos.mpr hc
  have hsize := enough_mass hc hz hdeg hdeg' hp
  have ha := lt_of_lt_of_le hr hsize
  by_cases h : price z u v s t ((1 / 2 - c) / a) 0 ≤ 2 / 27
  · refine ⟨_, 0, (div_pos hr ha).le, (div_le_one ha).mpr hsize, le_rfl, zero_le_one, ?_, h⟩
    rw [div_mul_cancel₀ _ ha.ne', zero_mul, add_zero]
  have hp1 := mul_lt_mul_of_pos_left (lt_of_not_ge h) ha
  rw [first_choice ha] at hp1
  have hlo : 1 / 5 ≤ c := by
    by_contra! hl
    have bound : z + (1 / 2 - c) * c ≤ 2 / 27 := by
      have hn := mul_nonneg (sub_nonneg.mpr hl.le)
        (show 0 ≤ 11 / 30 - 2 * c / 3 by linarith only [hl])
      linarith only [hz', hn]
    linarith only [hp1, mul_le_mul_of_nonneg_left hu hr.le, mul_le_mul_of_nonneg_left bound ha.le]
  have ht : s + (b - (1 - c) / 2) ^ 2 + z ≤ slack c := by
    have he : a = 1 - c - b := by linarith only [hab]
    rw [he] at hdeg''
    unfold slack
    linarith only [hdeg'', hp, hdeg]
  have hp2 : (a + b) * z + (1 / 2 - c) * (u + v) + budget c z ≤ (a + b) * (2 / 27) := by
    rw [hab]
    unfold budget
    linarith only [mul_le_mul_of_nonneg_left hdeg hr.le]
  rcases le_total (1 / 2 - c) b with hlarge | hsmall
  · have hb' := hr.trans_le hlarge
    refine ⟨0, _, le_rfl, zero_le_one, (div_pos hr hb').le, (div_le_one hb').mpr hlarge,
      ?_, choose_large hb' hp1 hp2 (large_cost hc hlarge hs hz hz' ht)⟩
    rw [zero_mul, zero_add, div_mul_cancel₀ _ hb'.ne']
  · have ht' : t ≤ a * b := by linarith only [hdeg'', hs]
    have hsize' : 1 / 2 - c ≤ a + b := by linarith only [hab]
    refine ⟨(1 / 2 - c - b) / a, 1, div_nonneg (sub_nonneg.mpr hsmall) ha.le,
      (div_le_one ha).mpr (by linarith only [hb, hsize]), zero_le_one, le_rfl,
      ?_, choose_small ha hr hsmall ht' hp1 hp2 (small_cost hlo hc hs hz hz' ht) hsize'⟩
    rw [div_mul_cancel₀ _ ha.ne', one_mul, sub_add_cancel]

/-! ### Build the weighted bisection -/

private lemma price_eq (G : SimpleGraph (Fin n)) (p q y : Fin n → ℝ)
    (hp : edgeSum G p = 0) (α β : ℝ) :
    edgeSum G (α • p + β • q + y) =
      price (edgeSum G y) (cross G p y) (cross G q y) (edgeSum G q) (cross G p q) α β := by
  rw [cost_add, cost_add, cross_add, cost_scale, cost_scale, hp, cross_scale, cross_scale,
    cross_scale, cross_symm G p (β • q), cross_scale, cross_symm G q p]
  unfold price
  ring

private lemma small_side (G : SimpleGraph (Fin n)) {p q y : Fin n → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (ht : G.CliqueFreeOn (Function.support (p + q)) 3)
    (hm : mass p + mass q = 1 - mass y)
    {α β : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hs : α * mass p + β * mass q = 1 / 2 - mass y) :
    let cut := α • p + β • q + y
    0 ≤ cut ∧ cut ≤ p + q + y ∧ mass cut = 1 / 2 ∧
    edgeSum G (p + q + y - cut) ≤ 2 / 27 := by
  let cut := α • p + β • q + y
  have h0 : 0 ≤ cut := by
    intro i
    exact add_nonneg (add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))) (hy i)
  have h1 : cut ≤ p + q + y := by
    intro i
    exact add_le_add_left (add_le_add (mul_le_of_le_one_left (hp i) ha')
      (mul_le_of_le_one_left (hq i) hb')) _
  have h2 : mass cut = 1 / 2 := by
    unfold cut
    rw [mass_add, mass_add, mass_scale, mass_scale, hs, sub_add_cancel]
  refine ⟨h0, h1, h2, ?_⟩
  have hn : 0 ≤ p + q + y - cut := fun i => sub_nonneg.mpr (h1 i)
  have hf : G.CliqueFreeOn (Function.support (p + q + y - cut)) 3 := by
    refine SimpleGraph.CliqueFreeOn.subset G ?_ ht
    intro i hi
    change p i + q i ≠ 0
    change p i + q i + y i - (α * p i + β * q i + y i) ≠ 0 at hi
    intro he
    have hp' : p i = 0 := by linarith only [he, show 0 ≤ p i from hp i, show 0 ≤ q i from hq i]
    have hq' : q i = 0 := by linarith only [he, hp']
    exact hi (by simp [hp', hq'])
  have hsum : mass (p + q + y - cut) = 1 / 2 := by
    have he := mass_add (p + q + y - cut) cut
    rw [sub_add_cancel, mass_add, mass_add, h2] at he
    linarith only [hm, he]
  have he := weighted_mantel G hn hf
  rw [hsum] at he
  change edgeSum G (p + q + y - cut) ≤ 2 / 27
  linarith only [he]

private lemma dense_cut (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    {w : Fin n → ℝ} (hw : 0 ≤ w) (hm : mass w = 1) (hedge : 8 / 27 < edgeSum G w) :
    ∃ cut : Fin n → ℝ, 0 ≤ cut ∧ cut ≤ w ∧ mass cut = 1 / 2 ∧
      edgeSum G cut ≤ 2 / 27 ∧ edgeSum G (w - cut) ≤ 2 / 27 := by
  obtain ⟨x, y, hx, hy, hw', ht, hmax, hdeg⟩ :=
    split_max G (k := 3) (by decide) hw (hG.cliqueFreeOn G)
  obtain ⟨p, q, hp, hq, hx', hi, hmax', hdeg'⟩ :=
    split_max G (k := 2) (by decide) hx ht
  have hsum : mass x = 1 - mass y := by
    rw [hw', mass_add] at hm
    linarith only [hm]
  have hc : mass y < 1 / 2 := by
    rw [hm, mul_one] at hmax
    linarith only [hsum, hedge, hmax]
  have hsum' : mass p + mass q = 1 - mass y := by
    rw [hx', mass_add] at hsum
    exact hsum
  have hzero := indep_cost G hi
  rw [hsum, hx', cross_add] at hdeg
  rw [hsum, hx', cost_add, hzero, zero_add] at hmax'
  rw [hw', hx', cost_add, cost_add, hzero, zero_add, cross_add] at hedge
  have he : 8 / 27 < edgeSum G q + cross G p q + cross G p y + cross G q y + edgeSum G y := by
    linarith only [hedge]
  obtain ⟨α, β, ha, ha', hb, hb', hs, hprice⟩ :=
    scalar_cut hsum' (mass_nn hq) hc (cost_nn G hq) (cost_nn G hy) (weighted_turan G hy hG)
      (cross_bound G hp hy).2 hdeg hmax' hdeg' he
  rw [hx'] at ht
  obtain ⟨h0, h1, h2, h3⟩ := small_side G hp hq hy ht hsum' ha ha' hb hb' hs
  rw [hw', hx']
  exact ⟨_, h0, h1, h2, (price_eq G p q y hzero α β).trans_le hprice, h3⟩

private lemma unit_cut (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    {w : Fin n → ℝ} (hw : 0 ≤ w) (hm : mass w = 1) :
    ∃ cut : Fin n → ℝ, 0 ≤ cut ∧ cut ≤ w ∧ mass cut = 1 / 2 ∧
      edgeSum G cut ≤ 2 / 27 ∧ edgeSum G (w - cut) ≤ 2 / 27 := by
  rcases le_or_gt (edgeSum G w) (8 / 27) with hs | hd
  · have h : edgeSum G ((1 / 2 : ℝ) • w) ≤ 2 / 27 := by
      rw [cost_scale]
      linarith only [hs]
    have he : w - (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • w := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨(1 / 2 : ℝ) • w, fun i => mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hw i),
      fun i => mul_le_of_le_one_left (hw i) (by norm_num : (1 / 2 : ℝ) ≤ 1), ?_, h, ?_⟩
    · rw [mass_scale, hm, mul_one]
    · rwa [he]
  exact dense_cut G hG hw hm hd

/-- Every nonnegative weighting of a K₄-free graph splits into two profiles of
equal mass, each of cost at most 2/27 times the square of the total mass. -/
theorem weighted_fractional_bisection_2_27 (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ 2 * (∑ i, x i) = ∑ i, w i ∧
      edgeSum G x ≤ (2 / 27 : ℝ) * (∑ i, w i) ^ 2 ∧
      edgeSum G (fun i => w i - x i) ≤ (2 / 27 : ℝ) * (∑ i, w i) ^ 2 := by
  have hw' : 0 ≤ w := hw
  rcases (mass_nn hw').eq_or_lt with h0 | hm
  · have he := weighted_turan G hw' hG
    have hz : (∑ i, w i) = 0 := h0.symm
    rw [← h0] at he
    refine ⟨fun _ => 0, fun i => ⟨le_rfl, hw i⟩, ?_, ?_, ?_⟩
    · simp [hz]
    · simpa [mass, hz] using weighted_turan G (w := fun _ => 0) le_rfl hG
    · simp only [sub_zero, hz]
      linarith only [he]
  let m := mass w
  let w' := m⁻¹ • w
  have hn : 0 ≤ w' := fun i => mul_nonneg (inv_nonneg.mpr hm.le) (hw i)
  have hsum : mass w' = 1 := (mass_scale _ _).trans (inv_mul_cancel₀ hm.ne')
  have hrec : m • w' = w := by
    funext i
    change m * (m⁻¹ * w i) = w i
    exact mul_inv_cancel_left₀ hm.ne' _
  obtain ⟨y, hy, hy', hs, ha, hb⟩ := unit_cut G hG hn hsum
  have recB : (fun i => w i - (m • y) i) = m • (w' - y) := by
    funext i
    change w i - m * y i = m * (w' i - y i)
    rw [mul_sub]
    exact congrArg (fun z => z - m * y i) (congrFun hrec i).symm
  have bound (z : Fin n → ℝ) (hz : edgeSum G z ≤ 2 / 27) :
      edgeSum G (m • z) ≤ (2 / 27 : ℝ) * (∑ i, w i) ^ 2 := by
    rw [cost_scale, mul_comm (2 / 27 : ℝ)]
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg m)
  refine ⟨m • y, ?_, ?_, bound _ ha, by rw [recB]; exact bound _ hb⟩
  · intro i
    exact ⟨mul_nonneg hm.le (hy i),
      (mul_le_mul_of_nonneg_left (hy' i) hm.le).trans_eq (congrFun hrec i)⟩
  · change 2 * mass (m • y) = m
    rw [mass_scale, hs]
    ring

/-- A universal finite bound with the two-sided rounding loss. -/
theorem k4_free_balanced_bipartition_2_27 (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) :
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ (2 / 27 : ℝ) * n ^ 2 + (((n - 1) / 2 : ℕ) : ℝ) ∧
      (innerEdges G Aᶜ : ℝ) ≤ (2 / 27 : ℝ) * n ^ 2 + (((n - 1) / 2 : ℕ) : ℝ) := by
  obtain ⟨x, hx, hs, h₁, h₂⟩ :=
    weighted_fractional_bisection_2_27 n G hG (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs h₁ h₂
  obtain ⟨A, hb, ha, hc⟩ := fractional_bisection_round n G x hx hs
  exact ⟨A, hb, ha.trans (add_le_add_left h₁ _), hc.trans (add_le_add_left h₂ _)⟩

/-- The challenge quantifiers with coefficient 2/27 for all K₄-free graphs. -/
theorem k4_free_balanced_bipartition_2_27_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (2 / 27 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (2 / 27 + ε) * n ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn G hG => ?_⟩
  have h : (1 : ℝ) < n * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hk : (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show (n - 1) / 2 ≤ n by omega)
  have he : (2 / 27 : ℝ) * n ^ 2 + (((n - 1) / 2 : ℕ) : ℝ) ≤ (2 / 27 + ε) * n ^ 2 := by
    linarith only [hk, mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n)]
  obtain ⟨A, hb, ha, hc⟩ := k4_free_balanced_bipartition_2_27 n G hG
  exact ⟨A, hb, ha.trans he, hc.trans he⟩

end Game7.Round4
