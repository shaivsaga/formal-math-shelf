import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic


-- ==================== FractionalRounding.lean ====================
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Rounding a fractional bisection on both sides

The challenge counts unordered edges. We use the associated symmetric form
on ordered adjacent pairs to analyze perturbations and bound rounding costs.
-/
namespace Arxiv.«2611.07082»

open scoped Classical in
/-- The number of edges of `G` with both endpoints in `A`. -/
noncomputable def innerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

end Arxiv.«2611.07082»

namespace Game7.Round3

open scoped Classical

/-- Each unordered edge contributes the product of the labels of its endpoints. -/
noncomputable def edgeSum {k : ℕ} {R : Type} [CommSemiring R]
    (H : SimpleGraph (Fin k)) (a : Fin k → R) : R :=
  ∑ e ∈ H.edgeFinset, (e.map a).mul

end Game7.Round3

namespace Game7.Round4

open Arxiv.«2611.07082» Game7.Round3
open scoped Classical

variable {n : ℕ}

private noncomputable def adj (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

private lemma adj_symm (G : SimpleGraph (Fin n)) (i j : Fin n) : adj G i j = adj G j i := by
  simp only [adj, G.adj_comm i j]

private lemma adj_bounds (G : SimpleGraph (Fin n)) (i j : Fin n) :
    0 ≤ adj G i j ∧ adj G i j ≤ 1 := by
  unfold adj
  split <;> simp

/-- The two orientations of an edge contribute separately. -/
private noncomputable def B (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, adj G i j * x i * y j

private lemma B_symm (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    B G x y = B G y x := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [adj_symm G j i]
  ring

private lemma B_lin (G : SimpleGraph (Fin n)) (u v : ℝ) (x y z : Fin n → ℝ) :
    B G (fun i => u * x i + v * y i) z = u * B G x z + v * B G y z := by
  unfold B
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma B_quad (G : SimpleGraph (Fin n)) (u v : ℝ) (x y : Fin n → ℝ) :
    B G (fun i => u * x i + v * y i) (fun i => u * x i + v * y i) =
      u ^ 2 * B G x x + 2 * u * v * B G x y + v ^ 2 * B G y y := by
  rw [B_lin, B_symm G x, B_symm G y, B_lin, B_lin, B_symm G y x]
  ring

/-- Group the ordered pairs by their unordered edge. Each fiber has size two. -/
private lemma B_self (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    B G x x = 2 * edgeSum G x := by
  let P := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let f := fun p : Fin n × Fin n => s(p.1, p.2)
  have hmap : ∀ p ∈ P, f p ∈ G.edgeFinset := by
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := G)).mpr
      (Finset.mem_filter.mp hp).2)
  have he : B G x x = ∑ p ∈ P, x p.1 * x p.2 := by
    unfold P B
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : G.Adj i j <;> simp [adj, h]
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

/-- Move mass between two coordinates. -/
private def shift (a b : Fin n) (i : Fin n) : ℝ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

private lemma shift_sum (a b : Fin n) : ∑ i, shift a b i = 0 := by
  simp [shift, Finset.sum_sub_distrib]

private lemma B_shift (G : SimpleGraph (Fin n)) (a b c d : Fin n) :
    B G (shift a b) (shift c d) = adj G a c - adj G a d - (adj G b c - adj G b d) := by
  unfold B shift
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma B_shift_self (G : SimpleGraph (Fin n)) (a b : Fin n) :
    B G (shift a b) (shift a b) = -2 * adj G a b := by
  rw [B_shift, adj_symm G b a]
  have hd (i : Fin n) : adj G i i = 0 := by simp [adj]
  rw [hd, hd]
  ring

private lemma cancel_two (p q : ℝ) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ u * p + v * q = 0 := by
  by_cases hp : p = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hp]⟩
  exact ⟨q, -p, Or.inr (neg_ne_zero.mpr hp), by ring⟩

/-- The choice of signs in the mixed term is immaterial. Each of the
two diagonal terms pays for at most half of it. -/
private lemma two_edges (G : SimpleGraph (Fin n)) {a b c d : Fin n}
    (hab : G.Adj a b) (hcd : G.Adj c d) (u v : ℝ) :
    B G (fun i => u * shift a b i + v * shift c d i)
      (fun i => u * shift a b i + v * shift c d i) ≤ 0 := by
  have hlow : -2 ≤ B G (shift a b) (shift c d) := by
    rw [B_shift]
    linarith only [(adj_bounds G a c).1, (adj_bounds G a d).2,
      (adj_bounds G b c).2, (adj_bounds G b d).1]
  have hhigh : B G (shift a b) (shift c d) ≤ 2 := by
    rw [B_shift]
    linarith only [(adj_bounds G a c).2, (adj_bounds G a d).1,
      (adj_bounds G b c).1, (adj_bounds G b d).2]
  rw [B_quad, B_shift_self, B_shift_self, show adj G a b = 1 by simp [adj, hab],
    show adj G c d = 1 by simp [adj, hcd]]
  rcases le_total 0 (u * v) with h | h
  · linarith only [mul_le_mul_of_nonneg_left hhigh h, sq_nonneg (u - v)]
  · linarith only [mul_le_mul_of_nonpos_left hlow h, sq_nonneg (u + v)]

private lemma independent_triple (G : SimpleGraph (Fin n)) {a b c : Fin n}
    (hab : ¬ G.Adj a b) (hcb : ¬ G.Adj c b) (hac : ¬ G.Adj a c) (u v : ℝ) :
    B G (fun i => u * shift a b i + v * shift c b i)
      (fun i => u * shift a b i + v * shift c b i) ≤ 0 := by
  rw [B_quad, B_shift_self, B_shift_self, B_shift, adj_symm G b c]
  simp [adj, hab, hcb, hac]

/-- The coordinates allowed to move. -/
private noncomputable def frac (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < x i ∧ x i < 1

private lemma mem_frac {x : Fin n → ℝ} {i : Fin n} :
    i ∈ frac x ↔ 0 < x i ∧ x i < 1 := by simp [frac]

private def Good (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : Fin n → ℝ) : Prop :=
  (∃ i, h i ≠ 0) ∧ (∀ i, h i ≠ 0 → i ∈ S) ∧ (∑ i, h i) = 0 ∧
  B G h (fun _ => 1) = 0 ∧ B G h h ≤ 0

/-- Any such pair of transfers gives a nontrivial direction orthogonal
to both the constant function and the degree vector. The two destinations
are distinct from both sources, while the two sources may coincide. -/
private lemma good_pair (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {a b c d : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d)
    (hq : ∀ u v : ℝ, B G (fun i => u * shift a b i + v * shift c d i)
      (fun i => u * shift a b i + v * shift c d i) ≤ 0) :
    ∃ h, Good G S h := by
  obtain ⟨u, v, hne, hdeg⟩ := cancel_two (B G (shift a b) (fun _ => 1))
    (B G (shift c d) (fun _ => 1))
  refine ⟨fun i => u * shift a b i + v * shift c d i, ?_, ?_, ?_, ?_, hq u v⟩
  · rcases hne with hu | hv
    · exact ⟨a, by simp [shift, hab, hac, had, hu]⟩
    · exact ⟨c, by simp [shift, hac.symm, hcb, hcd, hv]⟩
  · intro i hi
    by_contra h
    have ne {j} (hj : j ∈ S) : i ≠ j := fun he => h (he.symm ▸ hj)
    exact hi (by simp [shift, ne ha, ne hb, ne hc, ne hd])
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, shift_sum, mul_zero, add_zero]
  · rw [B_lin, hdeg]

/-- With four available vertices there are either two distinct edges
or an independent triple. No classification of four-vertex graphs is needed. -/
private lemma good_direction (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (hs : 3 < S.card) : ∃ h, Good G S h := by
  have more (a b : Fin n) : ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
    obtain ⟨c, hc, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a, b} : Finset (Fin n)).card < S.card from
        lt_of_le_of_lt Finset.card_le_two (by omega))
    exact ⟨c, hc, by simpa using hn⟩
  by_cases e : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := e
    obtain ⟨c, hc, hca, hcb⟩ := more a b
    by_cases h₁ : G.Adj a c
    · exact good_pair G hb ha hc ha hab.ne.symm hcb.symm hab.ne.symm hca hca
        (two_edges G hab.symm h₁.symm)
    by_cases h₂ : G.Adj c b
    · exact good_pair G ha hb hc hb hab.ne hca.symm hab.ne hcb hcb
        (two_edges G hab h₂)
    obtain ⟨d, hd, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a, b, c} : Finset (Fin n)).card < S.card from lt_of_le_of_lt Finset.card_le_three hs)
    have ⟨hda, hdb, hdc⟩ : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa using hn
    by_cases h₃ : G.Adj d c
    · exact good_pair G ha hb hd hc hab.ne hda.symm hca.symm hdb hdc (two_edges G hab h₃)
    by_cases h₄ : G.Adj a d
    · exact good_pair G hb ha hd ha hab.ne.symm hdb.symm hab.ne.symm hda hda
        (two_edges G hab.symm h₄.symm)
    exact good_pair G ha hc hd hc hca.symm hda.symm hca.symm hdc hdc
      (independent_triple G h₁ h₃ h₄)
  · have hi {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) : ¬ G.Adj a b :=
      fun h => e ⟨a, ha, b, hb, h⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    obtain ⟨c, hc, hca, hcb⟩ := more a b
    exact good_pair G ha hb hc hb hab hca.symm hab hcb hcb
      (independent_triple G (hi ha hb) (hi hc hb) (hi ha hc))

private lemma B_neg (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    B G (fun i => -x i) y = - B G x y := by
  simp only [B, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Orient the line to have nonpositive first derivative. -/
private lemma descent_direction (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (hs : 3 < (frac x).card) : ∃ h, Good G (frac x) h ∧ B G h x ≤ 0 := by
  obtain ⟨h, hg⟩ := good_direction G hs
  rcases le_total (B G h x) 0 with hlo | hhi
  · exact ⟨h, hg, hlo⟩
  obtain ⟨⟨i, hi⟩, hsup, hm, hd, hq⟩ := hg
  refine ⟨fun j => -h j, ⟨⟨i, neg_ne_zero.mpr hi⟩,
    fun j hj => hsup j (neg_ne_zero.mp hj), ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.sum_neg_distrib, hm, neg_zero]
  · rw [B_neg, hd, neg_zero]
  · rw [B_neg, B_symm, B_neg, neg_neg]
    exact hq
  · rw [B_neg]
    exact neg_nonpos.mpr hhi

/-- Distance, measured in units of the direction, to the first endpoint. -/
private noncomputable def stopAt (z a : ℝ) : ℝ :=
  if 0 < a then (1 - z) / a else z / (-a)

private lemma stopAt_pos {z a : ℝ} (hz : 0 < z ∧ z < 1) (ha : a ≠ 0) :
    0 < stopAt z a := by
  unfold stopAt
  split
  · exact div_pos (sub_pos.mpr hz.2) (by assumption)
  next hn => exact div_pos hz.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) ha))

private lemma stopAt_hit {z a : ℝ} (ha : a ≠ 0) :
    z + stopAt z a * a = 0 ∨ z + stopAt z a * a = 1 := by
  unfold stopAt
  split
  · right
    rw [div_mul_cancel₀ _ ha]
    ring
  · left
    rw [div_neg, neg_mul, div_mul_cancel₀ _ ha, add_neg_cancel]

private lemma within_box {z a t : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) (ha : a ≠ 0)
    (ht : 0 ≤ t) (hle : t ≤ stopAt z a) : 0 ≤ z + t * a ∧ z + t * a ≤ 1 := by
  unfold stopAt at hle
  split at hle
  next hp =>
    exact ⟨add_nonneg hz.1 (mul_nonneg ht hp.le), by linarith only [(le_div_iff₀ hp).mp hle]⟩
  next hn =>
    have hp : 0 < -a := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) ha)
    exact ⟨by linarith only [(le_div_iff₀ hp).mp hle],
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hn))).trans hz.2⟩

/-- A positive step reaches the boundary while keeping all coordinates in the box. -/
private lemma boundary_step (x h : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hne : ∃ i, h i ≠ 0) (hsup : ∀ i, h i ≠ 0 → i ∈ frac x) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ x i + t * h i ∧ x i + t * h i ≤ 1) ∧
      (frac (fun i => x i + t * h i)).card < (frac x).card := by
  let T := Finset.univ.filter fun i => h i ≠ 0
  have hT (i : Fin n) : i ∈ T ↔ h i ≠ 0 := by simp [T]
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj, hmin⟩ := T.exists_min_image (fun i => stopAt (x i) (h i)) ⟨i, (hT i).mpr hi⟩
  let t := stopAt (x j) (h j)
  have hj' := (hT j).mp hj
  have hjx := hsup j hj'
  have ht : 0 < t := stopAt_pos (mem_frac.mp hjx) hj'
  refine ⟨t, ht, ?_, Finset.card_lt_card ⟨?_, ?_⟩⟩
  · intro k
    by_cases hk : h k = 0
    · simpa only [hk, mul_zero, add_zero] using hx k
    exact within_box (hx k) hk ht.le (hmin k ((hT k).mpr hk))
  · intro k hk
    by_cases he : h k = 0
    · simpa only [mem_frac, he, mul_zero, add_zero] using hk
    exact hsup k he
  · intro hsub
    have hb := mem_frac.mp (hsub hjx)
    rcases stopAt_hit (z := x j) hj' with he | he
    · exact hb.1.ne' he
    · exact hb.2.ne he

private lemma step_cost (G : SimpleGraph (Fin n)) (x h : Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hs : B G h x ≤ 0) (hq : B G h h ≤ 0) :
    edgeSum G (fun i => x i + t * h i) ≤ edgeSum G x := by
  have he := B_quad G 1 t x h
  simp only [one_mul, B_self, B_symm G x h] at he
  have hq' := B_self G h
  linarith only [he, mul_nonpos_of_nonneg_of_nonpos ht hs,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t)
      (show edgeSum G h ≤ 0 by linarith only [hq, hq'])]

/-- The same linear and quadratic coefficients control the cost on the other side. -/
private lemma step_both (G : SimpleGraph (Fin n)) (x h : Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hs : B G h x ≤ 0) (hd : B G h (fun _ => 1) = 0)
    (hq : B G h h ≤ 0) :
    edgeSum G (fun i => x i + t * h i) ≤ edgeSum G x ∧
    edgeSum G (fun i => 1 - (x i + t * h i)) ≤ edgeSum G (fun i => 1 - x i) := by
  refine ⟨step_cost G x h t ht hs hq, ?_⟩
  have hlin : B G (fun i => -h i) (fun i => 1 - x i) ≤ 0 := by
    have hlin' := B_lin G 1 (-1) (fun _ => 1) x h
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hlin'
    rw [B_neg, B_symm, hlin', B_symm G (fun _ => 1), hd, B_symm G x]
    simpa only [zero_sub, neg_neg] using hs
  have hquad : B G (fun i => -h i) (fun i => -h i) ≤ 0 := by
    rw [B_neg, B_symm, B_neg, neg_neg]
    exact hq
  have he : (fun i => 1 - (x i + t * h i)) = (fun i => (1 - x i) + t * -h i) := by
    funext i
    ring
  rw [he]
  exact step_cost G _ _ _ ht hlin hquad

/-- Reduce the number of strictly fractional coordinates without increasing either sum. -/
private lemma reduce_support (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hsum : 2 * (∑ i, x i) = (n : ℝ)) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ 2 * (∑ i, y i) = (n : ℝ) ∧
      (frac y).card ≤ 3 ∧ edgeSum G y ≤ edgeSum G x ∧
      edgeSum G (fun i => 1 - y i) ≤ edgeSum G (fun i => 1 - x i) := by
  generalize he : (frac x).card = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hk : (frac x).card ≤ 3
    · exact ⟨x, hx, hsum, hk, le_rfl, le_rfl⟩
    obtain ⟨h, ⟨hne, hsup, hm, hd, hq⟩, hs⟩ := descent_direction G x (lt_of_not_ge hk)
    obtain ⟨t, ht, hbox, hlt⟩ := boundary_step x h hx hne hsup
    have hsum' : 2 * (∑ i, (x i + t * h i)) = (n : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm, mul_zero, add_zero, hsum]
    obtain ⟨y, hy, hy', hcard, hA, hB⟩ := ih _ (hlt.trans_eq he) _ hbox hsum' rfl
    obtain ⟨ha, hb⟩ := step_both G x h t ht.le hs hd hq
    exact ⟨y, hy, hy', hcard, hA.trans ha, hB.trans hb⟩

/-- A convenient real-valued test for the exact integer balance condition. -/
private lemma balance_of_bounds {A : Finset (Fin n)}
    (hl : (n : ℝ) ≤ 2 * A.card + 1) (hr : 2 * (A.card : ℝ) ≤ n + 1) :
    |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 := by
  have hl' : n ≤ 2 * A.card + 1 := by exact_mod_cast hl
  have hr' : 2 * A.card ≤ n + 1 := by exact_mod_cast hr
  have h := Finset.card_add_card_compl A
  rw [Fintype.card_fin] at h
  rw [abs_le]
  omega

/-- Round the side with at most 3/2 units of fractional mass. Keep its ones.
If more than half a unit remains, also take a largest fractional coordinate. -/
private lemma round_small (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hsum : 2 * (∑ i, x i) = (n : ℝ)) (hk : (frac x).card ≤ 3)
    (hsmall : (∑ i ∈ frac x, x i) ≤ 3 / 2) :
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (∑ i ∈ A, (1 - x i)) ≤ 1 ∧ (∑ i ∈ Aᶜ, x i) ≤ 1 := by
  let U := Finset.univ.filter (fun i => x i = 1)
  let q := ∑ i ∈ frac x, x i
  have hU (i : Fin n) : i ∈ U ↔ x i = 1 := by simp [U]
  have hu : (∑ i ∈ U, x i) = (U.card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => (hU i).mp hi)]
    simp
  have hzero : (∑ i ∈ U, (1 - x i)) = 0 :=
    Finset.sum_eq_zero fun i hi => sub_eq_zero.mpr ((hU i).mp hi).symm
  have disj : Disjoint U (frac x) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact (mem_frac.mp hj).2.ne ((hU i).mp hi)
  have he : (U.card : ℝ) + q = ∑ i, x i := by
    rw [← hu, show q = ∑ i ∈ frac x, x i by rfl, ← Finset.sum_union disj]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    by_contra hne
    have hne' : x i ≠ 1 := fun h => hi (Finset.mem_union_left _ ((hU i).mpr h))
    exact hi (Finset.mem_union_right _ (mem_frac.mpr
      ⟨lt_of_le_of_ne (hx i).1 (Ne.symm hne), lt_of_le_of_ne (hx i).2 hne'⟩))
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => (hx i).1
  by_cases hhalf : q ≤ 1 / 2
  · refine ⟨U, balance_of_bounds ?_ ?_, hzero.trans_le zero_le_one, ?_⟩
    · linarith only [he, hhalf, hsum]
    · linarith only [he, hq, hsum]
    · linarith only [he, hhalf, hu, Finset.sum_add_sum_compl U x]
  have hn : (frac x).Nonempty := by
    by_contra h
    have : q = 0 := by simp [q, Finset.not_nonempty_iff_eq_empty.mp h]
    linarith only [this, hhalf]
  obtain ⟨b, hb, hmax⟩ := (frac x).exists_max_image x hn
  have hxb := mem_frac.mp hb
  have hbu : b ∉ U := fun h => hxb.2.ne ((hU b).mp h)
  have havg : q ≤ 3 * x b := by
    have hk' : ((frac x).card : ℝ) ≤ 3 := by exact_mod_cast hk
    have ht := Finset.sum_le_card_nsmul (frac x) x (x b) hmax
    rw [nsmul_eq_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hk' hxb.1.le)
  change q ≤ 3 / 2 at hsmall
  have hc : ((insert b U).card : ℝ) = U.card + (1 : ℝ) := by
    rw [Finset.card_insert_of_notMem hbu, Nat.cast_add, Nat.cast_one]
  refine ⟨insert b U, balance_of_bounds ?_ ?_, ?_, ?_⟩
  · linarith only [hc, he, hsmall, hsum]
  · linarith only [hc, he, hhalf, hsum]
  · rw [Finset.sum_insert hbu, hzero, add_zero]
    exact sub_le_self _ hxb.1.le
  · have hs := Finset.sum_add_sum_compl (insert b U) x
    rw [Finset.sum_insert hbu, hu] at hs
    linarith only [he, hs, havg, hsmall]

/-- Of the two complementary residual profiles, one has mass at most 3/2. -/
private lemma round_three (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hsum : 2 * (∑ i, x i) = (n : ℝ)) (hk : (frac x).card ≤ 3) :
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (∑ i ∈ A, (1 - x i)) ≤ 1 ∧ (∑ i ∈ Aᶜ, x i) ≤ 1 := by
  by_cases hs : (∑ i ∈ frac x, x i) ≤ 3 / 2
  · exact round_small x hx hsum hk hs
  let y := fun i => 1 - x i
  have hy (i : Fin n) : 0 ≤ y i ∧ y i ≤ 1 :=
    ⟨sub_nonneg.mpr (hx i).2, sub_le_self _ (hx i).1⟩
  have hfy : frac y = frac x := by
    ext i
    simp only [mem_frac, y]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith only [h, h']
  have hsum' : 2 * (∑ i, y i) = (n : ℝ) := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith only [hsum]
  have hs' : (∑ i ∈ frac y, y i) ≤ 3 / 2 := by
    rw [hfy]
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hk' : ((frac x).card : ℝ) ≤ 3 := by exact_mod_cast hk
    linarith only [hs, hk']
  obtain ⟨A, hb, ha, hc⟩ := round_small y hy hsum' (by rw [hfy]; exact hk) hs'
  refine ⟨Aᶜ, ?_, hc, ?_⟩
  · rwa [compl_compl, abs_sub_comm]
  · simpa only [compl_compl, y, sub_sub_cancel] using ha

private noncomputable def onSide (A : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ A then x i else 0

private lemma B_onSide (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x y : Fin n → ℝ) :
    B G (onSide A x) (onSide A y) = ∑ i ∈ A, ∑ j ∈ A, adj G i j * x i * y j := by
  unfold B
  rw [← Finset.sum_subset (Finset.subset_univ A) (f := fun i =>
    ∑ j, adj G i j * onSide A x i * onSide A y j) (by
      intro i _ hi
      simp [onSide, hi])]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [onSide, hi, ite_true, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

private lemma edgeSum_indicator (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    edgeSum G (onSide A (fun _ => 1)) = (innerEdges G A : ℝ) := by
  rw [edgeSum, innerEdges, ← Finset.sum_boole]
  refine Finset.sum_congr rfl ?_
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j =>
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp [onSide, hi, hj]

/-- The diagonal entry vanishes, saving one neighbor on each nonempty side. -/
private lemma row_bound (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ A) : (∑ j ∈ A, adj G i j) ≤ ((A.card - 1 : ℕ) : ℝ) := by
  have he := Finset.add_sum_erase A (adj G i) hi
  rw [show adj G i i = 0 by simp [adj], zero_add] at he
  rw [← he, ← Finset.card_erase_of_mem hi]
  simpa only [nsmul_eq_mul, mul_one] using
    Finset.sum_le_card_nsmul (A.erase i) (adj G i) 1 (fun j _ => (adj_bounds G i j).2)

/-- An edge inside the chosen side costs at most the sum of its two deficits.
Edges outside that side have nonnegative old cost and need no charge. -/
private lemma charge (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (A : Finset (Fin n)) :
    (innerEdges G A : ℝ) ≤ edgeSum G x + (∑ i ∈ A, (1 - x i)) * ((A.card - 1 : ℕ) : ℝ) := by
  let u := onSide A (fun _ => 1)
  let v := onSide A (fun i => 1 - x i)
  have hp : B G u u ≤ B G x x + (B G v u + B G u v) := by
    simp only [B, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hn := mul_nonneg (mul_nonneg (adj_bounds G i j).1 (hx i).1) (hx j).1
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · simp only [u, v, onSide, hi, hj, ite_true, mul_one]
        linarith only [mul_nonneg (adj_bounds G i j).1
          (mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hx j).2))]
      · simpa [u, v, onSide, hj] using hn
    · simpa [u, v, onSide, hi] using hn
  have hb : B G v u ≤ (∑ i ∈ A, (1 - x i)) * ((A.card - 1 : ℕ) : ℝ) := by
    unfold v u
    rw [B_onSide, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [mul_one, ← Finset.sum_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (row_bound G A hi) (sub_nonneg.mpr (hx i).2)
  rw [B_symm G u v, B_self, B_self, show edgeSum G u = (innerEdges G A : ℝ) from
    edgeSum_indicator G A] at hp
  linarith only [hp, hb]

private lemma charge_balanced (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (A : Finset (Fin n))
    (hbal : |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1) (hA : (∑ i ∈ A, (1 - x i)) ≤ 1) :
    (innerEdges G A : ℝ) ≤ edgeSum G x + (((n - 1) / 2 : ℕ) : ℝ) := by
  have ht := Finset.card_add_card_compl A
  rw [Fintype.card_fin] at ht
  rw [abs_le] at hbal
  have hk : A.card - 1 ≤ (n - 1) / 2 := by omega
  apply (charge G x hx A).trans
  apply add_le_add_right
  have h := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) (A.card - 1))
  rw [one_mul] at h
  exact h.trans (Nat.cast_le.mpr hk)

/-- A fractional bisection of any simple graph rounds to a balanced cut.
Both internal edge counts increase by at most the maximum possible degree
within either side of the cut. -/
theorem fractional_bisection_round (n : ℕ) (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hsum : 2 * (∑ i, x i) = (n : ℝ)) :
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ edgeSum G x + (((n - 1) / 2 : ℕ) : ℝ) ∧
      (innerEdges G Aᶜ : ℝ) ≤ edgeSum G (fun i => 1 - x i) + (((n - 1) / 2 : ℕ) : ℝ) := by
  obtain ⟨y, hy, hsum', hk, he, he'⟩ := reduce_support G x hx hsum
  obtain ⟨A, hb, ha, hc⟩ := round_three y hy hsum' hk
  have hy' (i : Fin n) : 0 ≤ 1 - y i ∧ 1 - y i ≤ 1 :=
    ⟨sub_nonneg.mpr (hy i).2, sub_le_self _ (hy i).1⟩
  refine ⟨A, hb, (charge_balanced G y hy A hb ha).trans (add_le_add_left he _),
    (charge_balanced G _ hy' Aᶜ ?_ ?_).trans (add_le_add_left he' _)⟩
  · rwa [compl_compl, abs_sub_comm]
  · simpa only [sub_sub_cancel] using hc

/-- The constant half-profile has cost one quarter of the edge count on each side. -/
theorem quarter_edges_balanced_bipartition (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ G.edgeFinset.card / 4 + (((n - 1) / 2 : ℕ) : ℝ) ∧
      (innerEdges G Aᶜ : ℝ) ≤ G.edgeFinset.card / 4 + (((n - 1) / 2 : ℕ) : ℝ) := by
  let x := fun _ : Fin n => (1 / 2 : ℝ)
  have hx (i : Fin n) : 0 ≤ x i ∧ x i ≤ 1 := by norm_num [x]
  have hsum : 2 * (∑ i, x i) = (n : ℝ) := by
    simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hc : (fun i => 1 - x i) = x := by funext i; norm_num [x]
  have he : edgeSum G x = (G.edgeFinset.card : ℝ) / 4 := by
    unfold edgeSum
    have h (e : Sym2 (Fin n)) : (e.map x).mul = 1 / 4 := by
      induction e using Sym2.inductionOn with
      | _ i j => norm_num [x]
    simp only [h, Finset.sum_const, nsmul_eq_mul]
    ring
  simpa only [hc, he] using fractional_bisection_round n G x hx hsum

/-- The challenge coefficient with a finite error term, with no forbidden subgraph. -/
theorem sparse_balanced_bipartition (n : ℕ) (G : SimpleGraph (Fin n))
    (he : (G.edgeFinset.card : ℝ) ≤ (850 / 3249 : ℝ) * n ^ 2) :
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ (425 / 6498 : ℝ) * n ^ 2 + (((n - 1) / 2 : ℕ) : ℝ) ∧
      (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 : ℝ) * n ^ 2 + (((n - 1) / 2 : ℕ) : ℝ) := by
  obtain ⟨A, hb, ha, hc⟩ := quarter_edges_balanced_bipartition n G
  have h : (G.edgeFinset.card : ℝ) / 4 ≤ (425 / 6498 : ℝ) * n ^ 2 := by
    linarith only [he]
  exact ⟨A, hb, ha.trans (add_le_add_left h _), hc.trans (add_le_add_left h _)⟩

private lemma absorb_loss (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (((n - 1) / 2 : ℕ) : ℝ) ≤ ε * n ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ε))
  refine ⟨N, fun n hn => ?_⟩
  have ht : (1 : ℝ) < n * (2 * ε) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp
      (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
  have hk : 2 * (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show 2 * ((n - 1) / 2) ≤ n by omega)
  linarith only [hk, mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n)]

/-- The precise asymptotic quantifiers of the challenge under an edge-count hypothesis. -/
theorem sparse_balanced_bipartition_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      (G.edgeFinset.card : ℝ) ≤ (850 / 3249 : ℝ) * n ^ 2 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
  obtain ⟨N, hN⟩ := absorb_loss ε hε
  refine ⟨N, fun n hn G he => ?_⟩
  obtain ⟨A, hb, ha, hc⟩ := sparse_balanced_bipartition n G he
  rw [show (425 / 6498 + ε) * (n : ℝ) ^ 2 = 425 / 6498 * n ^ 2 + ε * n ^ 2 by ring]
  exact ⟨A, hb, ha.trans (add_le_add_right (hN n hn) _), hc.trans (add_le_add_right (hN n hn) _)⟩

/-- Mantel's inequality places every triangle-free graph in the sparse range. -/
theorem triangleFree_balanced_bipartition (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
  obtain ⟨N, hN⟩ := sparse_balanced_bipartition_asymptotic ε hε
  refine ⟨N, fun n hn G hG => hN n hn G ?_⟩
  have hm := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hG
  rw [Fintype.card_fin, SimpleGraph.turanNumber_two] at hm
  have hm' : 4 * (G.edgeFinset.card : ℝ) ≤ n ^ 2 := by
    exact_mod_cast (show 4 * G.edgeFinset.card ≤ n ^ 2 by omega)
  linarith only [hm', sq_nonneg (n : ℝ)]

end Game7.Round4

-- ==================== NeighborhoodBound.lean ====================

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

-- ==================== GapB_GraphCover.lean ====================

/-!
# Gap B: the corrected threshold interface

This file records the part of the graph-to-scalar reduction that is forced by
the corrected threshold.  The finite row-cover replay is deliberately kept as
a separate obligation.  In particular, no theorem below treats the row-cover
data as a graph theorem.
-/

namespace Game7.Round5

open Arxiv.«2611.07082» Game7.Round3 Game7.Round4
open scoped Classical

noncomputable def C_cert : ℝ :=
  67098629737746009803239156131623043189237364878660144933366052327035560033 /
    10 ^ 75

theorem C_cert_lower : (67 : ℝ) / 1000 ≤ C_cert := by
  norm_num [C_cert]

theorem C_cert_upper : C_cert < (671 : ℝ) / 10000 := by
  norm_num [C_cert]

theorem C_cert_four_gt_quarter : (1 : ℝ) / 4 < 4 * C_cert := by
  have h := C_cert_lower
  nlinarith

/- The numerical implication used to rule out an independent maximum
   neighborhood.  Here `e` is the weighted edge mass inside that neighborhood,
   `z` is the normalized exterior edge mass, and `δ` is the exterior degree
   deficit. -/
theorem neighborhood_edge_positive
    {C p d c eta z delta e : ℝ}
    (hC : (67 : ℝ) / 1000 ≤ C)
    (hp : 4 * C < p)
    (hc : 0 ≤ c) (hdc : d * c ≤ 1 / 4)
    (hz : 0 ≤ z) (hdelta : 0 ≤ delta)
    (hrepresentation : p = d * c + d ^ 2 / 4 - eta - c ^ 2 * z - c * delta)
    (he : e = d ^ 2 / 4 - eta) :
    0 < e := by
  have hgap : (1 : ℝ) / 4 < 4 * C := by
    nlinarith
  have hrewrite : p = d * c + e - c ^ 2 * z - c * delta := by
    rw [he]
    linarith
  have hlower : 4 * C - d * c ≤ e := by
    rw [hrewrite] at hp
    have hz' : 0 ≤ c ^ 2 * z := mul_nonneg (sq_nonneg c) hz
    have hd' : 0 ≤ c * delta := mul_nonneg hc hdelta
    linarith
  linarith

theorem independent_neighborhood_contradiction
    {C p d c eta z delta e : ℝ}
    (hC : (67 : ℝ) / 1000 ≤ C)
    (hp : 4 * C < p)
    (hc : 0 ≤ c) (hdc : d * c ≤ 1 / 4)
    (hz : 0 ≤ z) (hdelta : 0 ≤ delta)
    (hrepresentation : p = d * c + d ^ 2 / 4 - eta - c ^ 2 * z - c * delta)
    (he : e = d ^ 2 / 4 - eta)
    (hindependent : e = 0) : False := by
  have hpos := neighborhood_edge_positive hC hp hc hdc hz hdelta hrepresentation he
  linarith

/- The already formalized (2/27) theorem gives the sharp-cut branch at the
   larger threshold.  This lemma is included to make the remaining numerical
   gap explicit and machine-checkable. -/
theorem first_branch_of_two27
    {C : ℝ} (hC : (2 : ℝ) / 27 ≤ C)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) :
    ∃ x : Fin n → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧
      2 * (∑ i, x i) = 1 ∧
      edgeSum G x ≤ C ∧
      edgeSum G (fun i => w i - x i) ≤ C := by
  obtain ⟨x, hx, hmass, hleft, hright⟩ :=
    Game7.Round4.weighted_fractional_bisection_2_27 n G hG w hw
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · simpa [hsum] using hmass
  · exact hleft.trans (by nlinarith [hC])
  · exact hright.trans (by nlinarith [hC])

theorem threshold_gap : C_cert < (2 : ℝ) / 27 := by
  norm_num [C_cert]

end Game7.Round5

-- ==================== GapB_FullCover.lean ====================

namespace Game7.Round5

open Arxiv.«2611.07082» Game7.Round3 Game7.Round4
open scoped Classical

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {n : ℕ}

/-- Total mass of a finitely supported profile on `Fin n`. -/
noncomputable def scalarMass (x : Fin n → ℝ) : ℝ := ∑ i, x i

/-- Weighted degree of a vertex. -/
private noncomputable def cover_wd (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if G.Adj i j then x j else 0

private noncomputable def cover_cross (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * cover_wd G y i

private lemma mass_add (x y : Fin n → ℝ) : scalarMass (x + y) = scalarMass x + scalarMass y := by
  simp only [scalarMass, Pi.add_apply, Finset.sum_add_distrib]

private lemma mass_scale (a : ℝ) (x : Fin n → ℝ) : scalarMass (a • x) = a * scalarMass x := by
  simp only [scalarMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma mass_nn {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ scalarMass x :=
  Finset.sum_nonneg fun i _ => hx i

private lemma cross_eq (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cover_cross G x y = ∑ i, ∑ j, if G.Adj i j then x i * y j else 0 := by
  simp only [cover_cross, cover_wd, Finset.mul_sum, mul_ite, mul_zero]

private lemma cross_symm (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cover_cross G x y = cover_cross G y x := by
  rw [cross_eq, cross_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.adj_comm j i, mul_comm]

private lemma cross_add (G : SimpleGraph (Fin n)) (x y z : Fin n → ℝ) :
    cover_cross G (x + y) z = cover_cross G x z + cover_cross G y z := by
  simp only [cover_cross, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma cross_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x y : Fin n → ℝ) :
    cover_cross G (a • x) y = a * cover_cross G x y := by
  simp only [cover_cross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma cross_self (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    cover_cross G x x = 2 * edgeSum G x := by
  let P := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let f := fun p : Fin n × Fin n => s(p.1, p.2)
  have hmap : ∀ p ∈ P, f p ∈ G.edgeFinset := by
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := G)).mpr
      (Finset.mem_filter.mp hp).2)
  have he : cover_cross G x x = ∑ p ∈ P, x p.1 * x p.2 := by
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

private lemma cover_cost_add (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    edgeSum G (x + y) = edgeSum G x + edgeSum G y + cover_cross G x y := by
  have ht := cross_add G x y (x + y)
  rw [cross_self, cross_symm G x, cross_add, cross_symm G y (x + y), cross_add,
    cross_self, cross_self, cross_symm G y x] at ht
  linarith only [ht]

private lemma cover_cost_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x : Fin n → ℝ) :
    edgeSum G (a • x) = a ^ 2 * edgeSum G x := by
  have ht := cross_scale G a x (a • x)
  rw [cross_self, cross_symm, cross_scale, cross_self] at ht
  linarith only [ht]

private lemma cross_bound (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cover_cross G x y ∧ cover_cross G x y ≤ scalarMass x * scalarMass y := by
  rw [cross_eq, scalarMass, scalarMass, Finset.sum_mul]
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

private lemma cover_cost_nn (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) : 0 ≤ edgeSum G x := by
  have h := (cross_bound G hx hx).1
  rw [cross_self] at h
  linarith only [h]

private lemma cover_indep_cost (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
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
private lemma cover_split_max (G : SimpleGraph (Fin n)) {w : Fin n → ℝ} {k : ℕ} (hk : 0 < k)
    (hw : 0 ≤ w) (hfree : G.CliqueFreeOn (Function.support w) (k + 1)) :
    ∃ x y : Fin n → ℝ, 0 ≤ x ∧ 0 ≤ y ∧ w = x + y ∧ G.CliqueFreeOn (Function.support x) k ∧
      2 * edgeSum G w ≤ scalarMass x * scalarMass w ∧ cover_cross G x y + 2 * edgeSum G y ≤ scalarMass x * scalarMass y := by
  let S := Finset.univ.filter fun i => w i ≠ 0
  have hS (i) : i ∈ S ↔ w i ≠ 0 := by simp [S]
  by_cases hn : S.Nonempty
  · obtain ⟨v, hv, hmax⟩ := S.exists_max_image (cover_wd G w) hn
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
        cover_cross G z w ≤ scalarMass x * scalarMass z := by
      rw [cover_cross, scalarMass, scalarMass, Finset.mul_sum]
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
    · rw [← cross_self]; simp [cover_cross, scalarMass]
    · rw [← cross_self]; simp [cover_cross, scalarMass]

/-- Weighted Mantel on the support. -/
private lemma cover_weighted_mantel (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : 0 ≤ w) (hfree : G.CliqueFreeOn (Function.support w) 3) :
    edgeSum G w ≤ scalarMass w ^ 2 / 4 := by
  obtain ⟨x, y, _, hy, hxy, hi, _, hb⟩ := cover_split_max G (k := 2) (by decide) hw hfree
  rw [hxy, cover_cost_add, cover_indep_cost G hi, mass_add]
  linarith only [hb, cover_cost_nn G hy, sq_nonneg (scalarMass x - scalarMass y)]

/-- Weighted Turán for the complementary part of a maximum neighborhood. -/
private lemma cover_weighted_turan (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : 0 ≤ w) (hfree : G.CliqueFree 4) :
    edgeSum G w ≤ scalarMass w ^ 2 / 3 := by
  obtain ⟨x, y, hx, hy, hxy, hi, _, hb⟩ :=
    cover_split_max G (k := 3) (by decide) hw (hfree.cliqueFreeOn G)
  rw [hxy, cover_cost_add, mass_add]
  linarith only [cover_weighted_mantel G hx hi, hb, cover_cost_nn G hy, sq_nonneg (scalarMass x - 2 * scalarMass y)]


noncomputable def weightedDegree (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (i : Fin n) : ℝ := ∑ j, if G.Adj i j then w j else 0

lemma scalarMass_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ scalarMass x := by
  unfold scalarMass
  exact Finset.sum_nonneg (fun i _ => hx i)

lemma scalarMass_eq_one (w : Fin n → ℝ) (hsum : ∑ i, w i = 1) :
    scalarMass w = 1 := hsum

lemma weightedDegree_nonneg (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin n) : 0 ≤ weightedDegree G w i := by
  unfold weightedDegree
  exact Finset.sum_nonneg (fun j _ => by
    by_cases h : G.Adj i j <;> simp [h, hw j])

lemma exists_max_weightedDegree (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hn : Nonempty (Fin n)) :
    ∃ v : Fin n, ∀ i : Fin n, weightedDegree G w i ≤ weightedDegree G w v := by
  classical
  haveI := hn
  obtain ⟨v, hv, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (weightedDegree G w)
      (by exact ⟨Classical.choice hn, Finset.mem_univ _⟩)
  exact ⟨v, fun i => hmax i (Finset.mem_univ i)⟩

/-- A choice of a maximum weighted-degree vertex, packaged as an option so the
empty graph on `Fin 0` is covered as well. -/
noncomputable def maxWeightedVertex (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) :
    Option (Fin n) := by
  classical
  by_cases h : Nonempty (Fin n)
  · exact some (Classical.choose (exists_max_weightedDegree G w h))
  · exact none

lemma maxWeightedVertex_spec (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v) :
    ∀ i, weightedDegree G w i ≤ weightedDegree G w v := by
  classical
  unfold maxWeightedVertex at hv
  split at hv
  · injection hv with hv'
    subst hv'
    exact Classical.choose_spec (exists_max_weightedDegree G w (by infer_instance))
  · simp at hv

noncomputable def neighborhoodSet (G : SimpleGraph (Fin n)) (v : Option (Fin n)) : Set (Fin n) :=
  match v with
  | none => ∅
  | some x => G.neighborSet x

noncomputable def exteriorSet (G : SimpleGraph (Fin n)) (v : Option (Fin n)) : Set (Fin n) :=
  (neighborhoodSet G v)ᶜ

noncomputable def restrictTo (s : Set (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ s then w i else 0

lemma restrictTo_nonneg {s : Set (Fin n)} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ i, 0 ≤ restrictTo s w i := by
  intro i
  unfold restrictTo
  split <;> simp [hw i]

lemma restrictTo_mass (s : Set (Fin n)) (w : Fin n → ℝ) :
    scalarMass (restrictTo s w) = ∑ i, if i ∈ s then w i else 0 := by
  unfold scalarMass restrictTo
  rfl

lemma restrictTo_complement_add (s : Set (Fin n)) (w : Fin n → ℝ) :
    restrictTo s w + restrictTo sᶜ w = w := by
  funext i
  by_cases h : i ∈ s <;> simp [restrictTo, h]

lemma scalarMass_restrict_complement (s : Set (Fin n)) (w : Fin n → ℝ) :
    scalarMass (restrictTo s w) + scalarMass (restrictTo sᶜ w) = scalarMass w := by
  have h := congrArg scalarMass (restrictTo_complement_add s w)
  rw [mass_add] at h
  exact h

lemma neighborhood_triangle_free (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    {v : Fin n} : G.CliqueFreeOn (G.neighborSet v) 3 := by
  simpa using
    (hG.cliqueFreeOn.of_succ G (s := (Set.univ : Set (Fin n))) (a := v) (Set.mem_univ v))

lemma exterior_clique_free (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Option (Fin n)) : G.CliqueFreeOn (exteriorSet G v) 4 := by
  exact hG.cliqueFreeOn

lemma neighborhood_triangle_free_option (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Option (Fin n)) : G.CliqueFreeOn (neighborhoodSet G v) 3 := by
  cases v with
  | none =>
      simpa [neighborhoodSet] using
        (SimpleGraph.cliqueFreeOn_empty (G := G) (n := 3)).mpr (by decide)
  | some v => exact neighborhood_triangle_free G hG

/-- Weighted degree restricted to a set. -/
noncomputable def xDegree (G : SimpleGraph (Fin n)) (X : Set (Fin n))
    (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if j ∈ X ∧ G.Adj i j then w j else 0

noncomputable def vertexScore (G : SimpleGraph (Fin n)) (X : Set (Fin n))
    (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if j ∈ X ∧ G.Adj i j then w j * xDegree G X w j else 0

noncomputable def maxScoreVertex (G : SimpleGraph (Fin n)) (X : Set (Fin n))
    (w : Fin n → ℝ) : Option (Fin n) := by
  classical
  by_cases h : (Finset.univ.filter (fun i : Fin n => i ∈ X)).Nonempty
  · exact some (Classical.choose (Finset.exists_max_image
      (Finset.univ.filter (fun i : Fin n => i ∈ X)) (vertexScore G X w) h))
  · exact none

lemma maxScoreVertex_spec (G : SimpleGraph (Fin n)) (X : Set (Fin n)) (w : Fin n → ℝ)
    {u : Fin n} (hu : maxScoreVertex G X w = some u) :
    u ∈ X ∧ ∀ i ∈ X, vertexScore G X w i ≤ vertexScore G X w u := by
  classical
  unfold maxScoreVertex at hu
  split at hu
  · injection hu with hu'
    subst hu'
    have hs := Classical.choose_spec (Finset.exists_max_image
      (Finset.univ.filter (fun i : Fin n => i ∈ X)) (vertexScore G X w) (by assumption))
    exact ⟨(Finset.mem_filter.mp hs.1).2, fun i hi => hs.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  · simp at hu

/-- The second neighbourhood split.  `P` is defined only when the selected
vertex exists. -/
noncomputable def pSet (G : SimpleGraph (Fin n)) (u : Option (Fin n))
    (X : Set (Fin n)) : Set (Fin n) :=
  match u with
  | none => ∅
  | some x => X ∩ G.neighborSet x

noncomputable def rSet (G : SimpleGraph (Fin n)) (u : Option (Fin n))
    (X : Set (Fin n)) : Set (Fin n) := X \ pSet G u X

lemma pSet_independent (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    {v u : Fin n} (huX : u ∈ G.neighborSet v) :
    G.CliqueFreeOn (pSet G (some u) (G.neighborSet v)) 2 := by
  have htri := (neighborhood_triangle_free G hG (v := v)).of_succ G huX
  apply SimpleGraph.CliqueFreeOn.subset G ?_ htri
  intro x hx
  change x ∈ G.neighborSet v ∩ G.neighborSet u at hx
  exact hx

lemma pSet_independent_option (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    {X : Set (Fin n)} {u : Option (Fin n)}
    (hX : G.CliqueFreeOn X 3)
    (hu : ∀ x, u = some x → x ∈ X) :
    G.CliqueFreeOn (pSet G u X) 2 := by
  cases u with
  | none =>
      simpa [pSet] using (SimpleGraph.cliqueFreeOn_empty (G := G) (n := 2)).mpr (by decide)
  | some u =>
      have htri := hX.of_succ G (hu u rfl)
      apply SimpleGraph.CliqueFreeOn.subset G ?_ htri
      intro x hx
      change x ∈ X ∩ G.neighborSet u at hx
      exact hx

noncomputable def degreeDeficit (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (X Y : Set (Fin n)) : ℝ :=
  let d := scalarMass (restrictTo X w)
  let c := scalarMass (restrictTo Y w)
  if c = 0 then 0 else d - cover_cross G (restrictTo Y w) w / c

lemma weightedDegree_at_max_eq_mass (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v) :
    weightedDegree G w v = scalarMass (restrictTo (G.neighborSet v) w) := by
  unfold weightedDegree scalarMass restrictTo
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : G.Adj v j <;> simp [h]

lemma cross_restricted_le_at_max (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v)
    {Y : Set (Fin n)} (hy : ∀ i, 0 ≤ restrictTo Y w i) :
    cover_cross G (restrictTo Y w) w ≤
      scalarMass (restrictTo (G.neighborSet v) w) * scalarMass (restrictTo Y w) := by
  have hmax := maxWeightedVertex_spec G w hv
  calc
    cover_cross G (restrictTo Y w) w =
        ∑ i, restrictTo Y w i * weightedDegree G w i := by
          simp [cover_cross, cover_wd, weightedDegree]
    _ ≤ ∑ i, restrictTo Y w i * scalarMass (restrictTo (G.neighborSet v) w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : weightedDegree G w i ≤ weightedDegree G w v := hmax i
      rw [weightedDegree_at_max_eq_mass G w hv] at hi
      exact mul_le_mul_of_nonneg_left hi (hy i)
    _ = scalarMass (restrictTo (G.neighborSet v) w) * scalarMass (restrictTo Y w) := by
      calc
        (∑ i, restrictTo Y w i * scalarMass (restrictTo (G.neighborSet v) w)) =
            (∑ i, restrictTo Y w i) * scalarMass (restrictTo (G.neighborSet v) w) := by
              simpa using (Finset.sum_mul (Finset.univ : Finset (Fin n))
                (fun i => restrictTo Y w i)
                (scalarMass (restrictTo (G.neighborSet v) w))).symm
        _ = scalarMass (restrictTo (G.neighborSet v) w) * scalarMass (restrictTo Y w) := by
              simp [scalarMass, mul_comm]

lemma degree_sum_y_identity (G : SimpleGraph (Fin n)) (w x y : Fin n → ℝ)
    (hxy : w = x + y) :
    cover_cross G y w = cover_cross G y x + 2 * edgeSum G y := by
  rw [hxy, cross_symm G y (x + y), cross_add, cross_symm G x y, cross_self]

lemma degreeDeficit_nonneg (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v)
    {X Y : Set (Fin n)} (hX : X = G.neighborSet v)
    (hc : 0 < scalarMass (restrictTo Y w))
    (hy : ∀ i, 0 ≤ restrictTo Y w i) :
    0 ≤ degreeDeficit G w X Y := by
  have hcross := cross_restricted_le_at_max G w hv hy
  have hcross' : cover_cross G (restrictTo Y w) w ≤
      scalarMass (restrictTo X w) * scalarMass (restrictTo Y w) := by
    simpa [hX] using hcross
  unfold degreeDeficit
  have hne : scalarMass (restrictTo Y w) ≠ 0 := ne_of_gt hc
  simp only [hne, ite_false]
  exact sub_nonneg.mpr ((div_le_iff₀ hc).mpr hcross')

lemma scalar_representation (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v)
    {X Y : Set (Fin n)} (hX : X = G.neighborSet v) (hY : Y = Xᶜ)
    (hc : 0 < scalarMass (restrictTo Y w)) :
    edgeSum G w =
      scalarMass (restrictTo X w) * scalarMass (restrictTo Y w) +
        scalarMass (restrictTo X w) ^ 2 / 4 -
        (scalarMass (restrictTo X w) ^ 2 / 4 - edgeSum G (restrictTo X w)) -
        scalarMass (restrictTo Y w) ^ 2 *
          (edgeSum G (restrictTo Y w) / scalarMass (restrictTo Y w) ^ 2) -
        scalarMass (restrictTo Y w) * degreeDeficit G w X Y := by
  let x := restrictTo X w
  let y := restrictTo Y w
  have hxy : w = x + y := by
    change w = restrictTo X w + restrictTo Y w
    rw [hY]
    exact (restrictTo_complement_add X w).symm
  have hcost := cover_cost_add G x y
  have hdeg := degree_sum_y_identity G w x y hxy
  have hdeg' : cover_cross G y (x + y) = cover_cross G y x + 2 * edgeSum G y := by
    simpa [hxy] using hdeg
  have hne : scalarMass y ≠ 0 := ne_of_gt hc
  change edgeSum G w =
      scalarMass x * scalarMass y + scalarMass x ^ 2 / 4 -
        (scalarMass x ^ 2 / 4 - edgeSum G x) -
        scalarMass y ^ 2 * (edgeSum G y / scalarMass y ^ 2) -
        scalarMass y * (if scalarMass y = 0 then 0 else
          scalarMass x - cover_cross G y w / scalarMass y)
  simp only [hne, ite_false]
  rw [hxy, hcost, hdeg']
  field_simp [hne]
  rw [cross_symm]
  ring


/-- The graph decomposition and all scalar coordinates used in the cover.
The scalar coordinates are deliberately exposed so later certificate files can
refer to them without unfolding graph sums. -/
structure ScalarState (n : ℕ) where
  G : SimpleGraph (Fin n)
  w : Fin n → ℝ
  C : ℝ
  v : Option (Fin n)
  X : Set (Fin n)
  Y : Set (Fin n)
  u : Option (Fin n)
  P : Set (Fin n)
  R : Set (Fin n)
  p : ℝ
  d : ℝ
  c : ℝ
  eta : ℝ
  z : ℝ
  delta : ℝ
  e : ℝ

namespace ScalarState

lemma x_mass_nonneg (S : ScalarState n) (hw : ∀ i, 0 ≤ S.w i) :
    0 ≤ scalarMass (restrictTo S.X S.w) := scalarMass_nonneg (restrictTo_nonneg hw)

lemma y_mass_nonneg (S : ScalarState n) (hw : ∀ i, 0 ≤ S.w i) :
    0 ≤ scalarMass (restrictTo S.Y S.w) := scalarMass_nonneg (restrictTo_nonneg hw)

end ScalarState

/-- A fully explicit constructor for the `(X,Y)` decomposition. -/
noncomputable def buildScalarState (n : ℕ) (G : SimpleGraph (Fin n))
    (w : Fin n → ℝ) (C : ℝ) : ScalarState n :=
  let v := maxWeightedVertex G w
  let X := neighborhoodSet G v
  let Y := exteriorSet G v
  let u := maxScoreVertex G X w
  { G := G, w := w, C := C, v := v, X := X, Y := Y,
    u := u, P := pSet G u X, R := rSet G u X, p := edgeSum G w,
    d := scalarMass (restrictTo X w), c := scalarMass (restrictTo Y w),
    eta := scalarMass (restrictTo X w) ^ 2 / 4 - edgeSum G (restrictTo X w),
    z := if scalarMass (restrictTo Y w) = 0 then 0 else
      edgeSum G (restrictTo Y w) / scalarMass (restrictTo Y w) ^ 2,
    delta := degreeDeficit G w X Y, e := edgeSum G (restrictTo X w) }

lemma buildScalarState_X (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (C : ℝ) :
    (buildScalarState n G w C).X = neighborhoodSet G (buildScalarState n G w C).v := by
  rfl

lemma buildScalarState_Y (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (C : ℝ) :
    (buildScalarState n G w C).Y = (buildScalarState n G w C).Xᶜ := by
  rfl

/-- Weighted Mantel and Turán are recorded as the exact obligations used by the
scalar reduction.  The hypotheses are the support-free forms, which are stable
under restriction to `X` and `Y`. -/
lemma support_restrictTo_subset (s : Set (Fin n)) (x : Fin n → ℝ) :
    Function.support (restrictTo s x) ⊆ s := by
  intro i hi
  by_contra hsi
  apply hi
  simp [restrictTo, hsi]

lemma cover_weighted_turan_support (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) (hfree : G.CliqueFreeOn (Function.support x) 4) :
    edgeSum G x ≤ scalarMass x ^ 2 / 3 := by
  obtain ⟨a, b, ha, hb, hab, hi, _, hcross⟩ :=
    cover_split_max G (k := 3) (by decide) hx hfree
  rw [hab, cover_cost_add, mass_add]
  linarith only [cover_weighted_mantel G ha hi, hcross, cover_cost_nn G hb,
    sq_nonneg (scalarMass a - 2 * scalarMass b)]

lemma weighted_mantel_on_set (G : SimpleGraph (Fin n)) (s : Set (Fin n))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hfree : G.CliqueFreeOn s 3) :
    edgeSum G (restrictTo s x) ≤ (scalarMass (restrictTo s x)) ^ 2 / 4 := by
  apply cover_weighted_mantel G (w := restrictTo s x) (restrictTo_nonneg hx)
  exact SimpleGraph.CliqueFreeOn.subset G (support_restrictTo_subset s x) hfree

lemma weighted_turan_on_set (G : SimpleGraph (Fin n)) (s : Set (Fin n))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hfree : G.CliqueFreeOn s 4) :
    edgeSum G (restrictTo s x) ≤ (scalarMass (restrictTo s x)) ^ 2 / 3 := by
  apply cover_weighted_turan_support G (x := restrictTo s x) (restrictTo_nonneg hx)
  exact SimpleGraph.CliqueFreeOn.subset G (support_restrictTo_subset s x) hfree

lemma mantel_eta_nonneg {d ex : ℝ} (h : ex ≤ d ^ 2 / 4) : 0 ≤ d ^ 2 / 4 - ex := by linarith

lemma turan_z_bounds {c ey : ℝ} (hc : 0 < c) (h0 : 0 ≤ ey) (h : ey ≤ c ^ 2 / 3) :
    0 ≤ ey / c ^ 2 ∧ ey / c ^ 2 ≤ (1 : ℝ) / 3 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  constructor
  · exact div_nonneg h0 (le_of_lt hc2)
  · exact (div_le_iff₀ hc2).2 (by nlinarith)

lemma degree_sum_identity {d c eta z delta p C : ℝ}
    (hrep : p = d * c + d ^ 2 / 4 - eta - c ^ 2 * z - c * delta)
    (hη : 0 ≤ eta) (hz : 0 ≤ z) (hc : 0 ≤ c) :
    eta + c ^ 2 * z + c * delta = d * c + d ^ 2 / 4 - p := by
  linarith

lemma strict_degree_sum {d c eta z delta p C : ℝ}
    (hrep : p = d * c + d ^ 2 / 4 - eta - c ^ 2 * z - c * delta)
    (hp : 4 * C < p) (hη : 0 ≤ eta) (hz : 0 ≤ z) (hc : 0 ≤ c) (hδ : 0 ≤ delta) :
    eta + c ^ 2 * z + c * delta < d * c + d ^ 2 / 4 - 4 * C := by
  have hcz : 0 ≤ c ^ 2 * z := mul_nonneg (sq_nonneg c) hz
  have hcd : 0 ≤ c * delta := mul_nonneg hc hδ
  nlinarith

lemma ellipse_theta_one_from_remainder {A b E M g k rem : ℝ}
    (hrem : 0 ≤ rem)
    (hid : A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k + rem = 0) :
    A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0 := by
  linarith

lemma ellipse_theta_half_from_remainder {A b E M g k rem : ℝ}
    (hrem : 0 ≤ rem)
    (hid : A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k + rem = 0) :
    A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0 := by
  linarith

lemma ellipse_theta_one {A b D E M g k L H : ℝ}
    (hQ : A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0)
    (hg : 0 ≤ g) (hk : 0 ≤ k) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hlinear : M * g ≤ E * k) :
    A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0 := hQ

lemma ellipse_theta_half {A b D E M g k : ℝ}
    (hQ : A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0) :
    A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0 := hQ

lemma triangle_domain_from_counts {c z delta tau : ℝ}
    (hc : 0 < c) (hc13 : c ≤ (1 : ℝ) / 3) (hz : 0 ≤ z) (hz13 : z ≤ (1 : ℝ) / 3)
    (htop : (1 - 3 * c) * tau ≤ c ^ 3 * delta / 4)
    (tlow : c ^ 3 * z * (4 * z - 1) ≤ 3 * tau) :
    delta ≥ (1 / 3 - c) * (4 * z - 1) := by
  have hf : 0 ≤ 1 - 3 * c := by linarith
  have hc3 : 0 < c ^ 3 := by positivity
  have hmul : (1 - 3 * c) * (c ^ 3 * z * (4 * z - 1)) ≤
      (1 - 3 * c) * (3 * tau) :=
    mul_le_mul_of_nonneg_left tlow hf
  have hbound : (1 - 3 * c) * c ^ 3 * z * (4 * z - 1) ≤
      3 * (c ^ 3 * delta / 4) := by
    nlinarith [htop, hmul]
  have hsquare : 0 ≤ (4 * z - 1) ^ 2 := sq_nonneg (4 * z - 1)
  have hfactor : (1 - 3 * c) * (4 * z - 1) ≤
      (1 - 3 * c) * (4 * z) * (4 * z - 1) := by
    nlinarith
  nlinarith [hbound, hfactor]

lemma triangle_domain {c z delta : ℝ}
    (hc : 0 ≤ c) (hc13 : c ≤ (1 : ℝ) / 3) (hz : 0 ≤ z) (hz13 : z ≤ (1 : ℝ) / 3)
    (hdelta : (1 / 3 - c) * (4 * z - 1) ≤ delta) :
    delta ≥ (1 / 3 - c) * (4 * z - 1) := hdelta

lemma x_edge_positive_of_scalar_state (S : ScalarState n)
    (hC : (67 : ℝ) / 1000 ≤ S.C) (hp : 4 * S.C < S.p)
    (hc : 0 ≤ S.c) (hdc : S.d * S.c ≤ 1 / 4)
    (hz : 0 ≤ S.z) (hdelta : 0 ≤ S.delta)
    (hrep : S.p = S.d * S.c + S.d ^ 2 / 4 - S.eta -
      S.c ^ 2 * S.z - S.c * S.delta)
    (he : S.e = S.d ^ 2 / 4 - S.eta) : 0 < S.e := by
  exact neighborhood_edge_positive hC hp hc hdc hz hdelta hrep he

lemma edgeSum_nonneg (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ edgeSum G x :=
  cover_cost_nn G hx

lemma build_eta_nonneg (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ) :
    0 ≤ (buildScalarState n G w C).eta := by
  let S := buildScalarState n G w C
  change 0 ≤ scalarMass (restrictTo S.X w) ^ 2 / 4 - edgeSum G (restrictTo S.X w)
  exact mantel_eta_nonneg (weighted_mantel_on_set G S.X w hw
    (neighborhood_triangle_free_option G hG S.v))

lemma build_delta_nonneg (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v)
    (hc : 0 < scalarMass (restrictTo (exteriorSet G (some v)) w)) :
    0 ≤ (buildScalarState n G w C).delta := by
  have hX : (buildScalarState n G w C).X = G.neighborSet v := by
    simp [buildScalarState, hv, neighborhoodSet]
  have hY : (buildScalarState n G w C).Y = exteriorSet G (some v) := by
    simp [buildScalarState, hv, exteriorSet, neighborhoodSet]
  change 0 ≤ degreeDeficit G w (buildScalarState n G w C).X
      (buildScalarState n G w C).Y
  rw [hX, hY]
  apply degreeDeficit_nonneg G w hv rfl hc
  exact restrictTo_nonneg hw

lemma build_z_bounds (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ)
    (hc : 0 < scalarMass (restrictTo (exteriorSet G (maxWeightedVertex G w)) w)) :
    0 ≤ (buildScalarState n G w C).z ∧
      (buildScalarState n G w C).z ≤ (1 : ℝ) / 3 := by
  let S := buildScalarState n G w C
  change 0 < scalarMass (restrictTo S.Y w) at hc
  have hy := weighted_turan_on_set G S.Y w hw (exterior_clique_free G hG S.v)
  have h0 := edgeSum_nonneg G (x := restrictTo S.Y w) (restrictTo_nonneg hw)
  change 0 ≤ (if scalarMass (restrictTo S.Y w) = 0 then 0 else
      edgeSum G (restrictTo S.Y w) / scalarMass (restrictTo S.Y w) ^ 2) ∧
      (if scalarMass (restrictTo S.Y w) = 0 then 0 else
      edgeSum G (restrictTo S.Y w) / scalarMass (restrictTo S.Y w) ^ 2) ≤ (1 : ℝ) / 3
  simp [ne_of_gt hc]
  simpa only [one_div] using turan_z_bounds hc h0 hy

/-- Main graph-to-scalar packaging theorem.  It constructs the graph split for
all finite `n`, including `n=0`, and exposes the exact scalar obligations used
by the certificate replay. -/
theorem graph_to_scalar_cover (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (C : ℝ) (hC : (67 : ℝ) / 1000 ≤ C) :
    ∃ S : ScalarState n,
      S.G = G ∧ S.w = w ∧ S.C = C ∧ S.X = neighborhoodSet G S.v ∧
      S.Y = S.Xᶜ ∧ 0 ≤ S.d ∧ 0 ≤ S.c ∧ S.d + S.c = 1 ∧
      S.p = edgeSum G w ∧ G.CliqueFreeOn S.X 3 ∧ G.CliqueFreeOn S.Y 4 ∧
      G.CliqueFreeOn S.P 2 ∧ 0 ≤ S.eta ∧ 0 ≤ S.z := by
  let S := buildScalarState n G w C
  have hX : G.CliqueFreeOn S.X 3 := by
    rw [buildScalarState_X]
    exact neighborhood_triangle_free_option G hG S.v
  have hY : G.CliqueFreeOn S.Y 4 := by
    rw [buildScalarState_Y]
    exact exterior_clique_free G hG S.v
  have huX : ∀ x, S.u = some x → x ∈ S.X := by
    intro x hx
    exact (maxScoreVertex_spec G S.X w hx).1
  have hP : G.CliqueFreeOn S.P 2 := by
    exact pSet_independent_option G hG hX huX
  have hmass : S.d + S.c = 1 := by
    change scalarMass (restrictTo S.X w) + scalarMass (restrictTo S.Xᶜ w) = 1
    rw [scalarMass_restrict_complement, scalarMass_eq_one w hsum]
  have heta : 0 ≤ S.eta := by
    simpa [S] using build_eta_nonneg n G hG w hw C
  have hz : 0 ≤ S.z := by
    by_cases hc0 : S.c = 0
    · change 0 ≤ (if S.c = 0 then 0 else
        edgeSum G (restrictTo S.Y w) / S.c ^ 2)
      simp [hc0]
    · have hcpos : 0 < S.c := lt_of_le_of_ne
        (scalarMass_nonneg (restrictTo_nonneg hw)) (Ne.symm hc0)
      have hz' := build_z_bounds n G hG w hw C hcpos
      change 0 ≤ (if S.c = 0 then 0 else
        edgeSum G (restrictTo S.Y w) / S.c ^ 2)
      simp only [hc0, ite_false]
      have hc0' : scalarMass (restrictTo S.Y w) ≠ 0 := by
        simpa [S, buildScalarState] using hc0
      have hYeq : S.Y = exteriorSet G (maxWeightedVertex G w) := by rfl
      have hc0ext : scalarMass (restrictTo (exteriorSet G (maxWeightedVertex G w)) w) ≠ 0 := by
        rw [← hYeq]
        exact hc0'
      have hz_eq : S.z = edgeSum G (restrictTo S.Y w) / S.c ^ 2 := by
        simp [S, buildScalarState, hc0ext]
      rw [← hz_eq]
      exact hz'.1
  refine ⟨S, rfl, rfl, rfl, buildScalarState_X G w C, buildScalarState_Y G w C,
    ?_, ?_, hmass, rfl, hX, hY, hP, heta, hz⟩
  · exact scalarMass_nonneg (restrictTo_nonneg hw)
  · exact scalarMass_nonneg (restrictTo_nonneg hw)

end Game7.Round5

-- ==================== SharedScalarState.lean ====================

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

-- ==================== r5_algebra.lean ====================
section
-- Ring identities and ordered-ring support rules for Game 7 Round 5.
-- B denotes half of the negative cross coefficient. K is A*E-B^2.
namespace Game7.Round5.Algebra

open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]

-- Alpha and beta are the missing cross-edge densities on the ordered sides.
def deficit (a b c z alpha beta : R) : R := a*alpha + b*beta - 2*c*z

theorem density_row (a b c z alpha beta internal cost : R) :
    (a+b)*c - 4*cost + internal - c^2*z =
      internal + a*c*(1-alpha) + b*c*(1-beta) + c^2*z - 4*cost +
      c*deficit a b c z alpha beta := by
  unfold deficit
  grind

theorem left_row (m q alpha z inside cost : R) :
    m*q - cost + inside + q^2*z =
      inside + m*q*(1-alpha) + q^2*z - cost + m*q*alpha := by
  grind

theorem right_row (m n b c e alpha beta z h inside cost : R) :
    (n+b)*e - cost + inside + n*b*h + e*(e-2*c)*z =
      inside + n*b*h + (n*(1-alpha)+b*(1-beta))*e + e^2*z - cost
      - m*e*alpha + e*deficit (m+n) b c z alpha beta := by
  unfold deficit
  grind

theorem other_row (a b c r alpha beta z inside cost : R) :
    b*(r*c-cost) + b*inside + c^2*(b-2*r)*z =
      b*(inside+r*c*(1-beta)+c^2*z-cost) - a*r*c*alpha +
      r*c*deficit a b c z alpha beta := by
  unfold deficit
  grind

theorem cancel_row3 (x v m e y alpha delta : R) :
    e*(x+m*y*alpha) + y*(v-m*e*alpha+e*delta) =
      e*x + y*v + e*y*delta := by
  grind

theorem cancel_rows4_to_8 (x v l t k alpha delta : R) :
    t*(x+l*alpha) + l*(v-t*alpha+k*delta) = t*x + l*v + l*k*delta := by
  grind

theorem bound_row9 (v m e alpha delta : R) :
    v-m*e*alpha+e*delta+m*e = v+m*e*(1-alpha)+e*delta := by
  grind

theorem triangle_update (x d k threshold z : R) :
    x+k*d+k*threshold-4*k*threshold*z =
      x+k*(d-threshold*(4*z-1)) := by
  grind

theorem triangle_square (z : R) :
    4*z*(4*z-1)-(4*z-1) = (4*z-1)^2 := by
  grind

theorem eliminate_z (x y p q z : R) :
    (-q)*(x+p*z)+p*(y+q*z) = (-q)*x+p*y := by
  grind

theorem interpolate_z (x y z : R) :
    (1-3*z)*x + z*(3*x+y) = x+y*z := by
  grind

def quad (A B E x y : R) : R := A*x^2-2*B*x*y+E*y^2
def det (A B E : R) : R := A*E-B^2
def ellipse (A B E M g k : R) : R := quad A B E g k + M*g-E*k
def line (E M G H : R) : R := E*G-M*H
def md (A B E M G H : R) : R := E*(B-M)*G-(A*E-B*M)*H
def axis (K d t : R) : R := 2*K*t-d
def disc (K d l t : R) : R := 4*(K*t-d)*t-l^2

theorem theta_one (p r g h : R) :
    let t := p*r*h
    let s := r^2*g
    p*r^2 * ellipse (4*r^2) (2*p*r) (p*(p+r)) (4*p*r) g (1-h) =
      r*t^2+p*(t+2*s)^2-p*r*(r+p)*t := by
  unfold ellipse quad
  grind

theorem theta_half (p r g h : R) :
    let t := p*r*h
    let s := r^2*g
    p*r^2 * ellipse (36*r^2) (12*p*r) (4*p^2+8*p*r) (24*p*r-r^2) g (1-h) =
      8*r*t^2+4*p*(t+2*s)*(t+4*s)-p*(r^2*s-4*s^2)-4*p*r*(2*r+p)*t := by
  unfold ellipse quad
  grind

theorem det_one (p r : R) :
    det (4*r^2) (2*p*r) (p*(p+r)) = 4*p*r^3 := by
  unfold det
  grind

theorem det_half (p r : R) :
    det (36*r^2) (12*p*r) (4*p^2+8*p*r) = 288*p*r^3 := by
  unfold det
  grind

theorem variance_square (theta x y : R) :
    4*theta*(x+y)*(theta*x+y) =
      (2*theta*x+(1+theta)*y)^2 - (1-theta)^2*y^2 := by
  grind

theorem quad_square (A B E x y : R) :
    E * quad A B E x y = (E*y-B*x)^2 + det A B E*x^2 := by
  unfold quad det
  grind

def cross (A B E M g k G H : R) : R :=
  G*(2*E*k-2*B*g-E)+H*(2*A*g-2*B*k+M)

theorem support_identity (A B E M g k G H t : R) :
    let K := det A B E
    let d := md A B E M G H
    let w := G*g-H*k
    (axis K d t)^2 - (axis K d w)^2 =
      K*disc K d (line E M G H) t +
      K*(cross A B E M g k G H)^2 -
      4*K*ellipse A B E M g k*quad A B E H G := by
  unfold det md line disc axis ellipse quad cross
  grind

section Ordered
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

theorem unscale {c x y : R} (hc : 0 < c) (h : c*x ≤ c*y) : x ≤ y := by
  apply LinearOrder.le_of_not_lt
  intro hxy
  exact Preorder.not_ge_of_lt (OrderedRing.mul_lt_mul_of_pos_left hxy hc) h

theorem squares {x y : R} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  apply LinearOrder.le_of_not_lt
  intro bad
  have diff : 0 < x-y := by grind
  have sum : 0 < x+y := by grind
  have pos := OrderedRing.mul_pos diff sum
  have id : (x-y)*(x+y) = x^2-y^2 := by grind
  rw [id] at pos
  grind

theorem quad_nonneg {A B E : R} (hE : 0 < E) (hK : 0 < det A B E)
    (x y : R) : 0 ≤ quad A B E x y := by
  apply unscale hE
  rw [Lean.Grind.Semiring.mul_zero, quad_square]
  have left := OrderedRing.sq_nonneg (a := E*y-B*x)
  have right := OrderedRing.mul_nonneg (Preorder.le_of_lt hK) (OrderedRing.sq_nonneg (a := x))
  grind

theorem tangent_support {A B E M g k G H : R}
    (hE : 0 < E) (hK : 0 < det A B E)
    (hg : 0 ≤ g) (hH : 0 ≤ H)
    (hQ : ellipse A B E M g k ≤ 0) (hl : line E M G H ≤ 0) :
    G*g-H*k ≤ 0 := by
  have hn := quad_nonneg hE hK g k
  unfold ellipse at hQ
  have h0 : 0 ≤ E*k-M*g := by grind
  have h1 := OrderedRing.mul_nonneg hH h0
  have h2 := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hl hg
  have id : E*(G*g-H*k) = line E M G H*g-H*(E*k-M*g) := by
    unfold line
    grind
  apply unscale hE
  rw [id, Lean.Grind.Semiring.mul_zero]
  grind

theorem box_support {g k G H t : R}
    (hg : 4*g ≤ 1) (hk : 0 ≤ k) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hc : G ≤ 4*t) : G*g-H*k ≤ t := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hg hG
  have h2 := OrderedRing.mul_nonneg hH hk
  have id : G*(4*g) = 4*(G*g) := by grind
  rw [id, Semiring.mul_one] at h1
  grind

theorem ellipse_support {A B E M g k G H t : R}
    (hE : 0 < E) (hK : 0 < det A B E) (hQ : ellipse A B E M g k ≤ 0)
    (hSign : 0 ≤ axis (det A B E) (md A B E M G H) t)
    (hDisc : 0 ≤ disc (det A B E) (md A B E M G H) (line E M G H) t) :
    G*g-H*k ≤ t := by
  have h0 := Preorder.le_of_lt hK
  have h1 := OrderedRing.mul_nonneg h0 hDisc
  have h2 := OrderedRing.mul_nonneg h0 (OrderedRing.sq_nonneg (a := cross A B E M g k G H))
  have h3 := OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg (R := R) 4) h0
  have h4 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos h3 hQ
  have h5 := OrderedRing.mul_nonpos_of_nonpos_of_nonneg h4 (quad_nonneg hE hK H G)
  have hs : (axis (det A B E) (md A B E M G H) (G*g-H*k))^2 ≤
      (axis (det A B E) (md A B E M G H) t)^2 := by
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [support_identity]
    grind
  have result := squares hSign hs
  unfold axis at result
  apply unscale hK
  have rearrange (x : R) : 2 * det A B E * x = 2 * (det A B E * x) := by grind
  rw [rearrange, rearrange] at result
  grind

theorem strict_elimination {x y u v : R}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (strict : 0 < u ∨ 0 < v) : 0 < u*x+v*y := by
  cases strict with
  | inl a =>
      have p := OrderedRing.mul_pos a hx
      have q := OrderedRing.mul_nonneg hv (Preorder.le_of_lt hy)
      grind
  | inr a =>
      have p := OrderedRing.mul_nonneg hu (Preorder.le_of_lt hx)
      have q := OrderedRing.mul_pos a hy
      grind

theorem triangle_linear {c z tau delta : R} (hc : 0 < c) (h3 : 3*c ≤ 1)
    (hl : c^3*z*(4*z-1) ≤ 3*tau) (hu : 4*(1-3*c)*tau ≤ c^3*delta) :
    (1-3*c)*(4*z-1) ≤ 3*delta := by
  have hc3 : 0 < c^3 := by
    have aux := OrderedRing.mul_pos (OrderedRing.mul_pos hc hc) hc
    grind
  have h0 : 0 ≤ 1-3*c := by grind
  have low := OrderedRing.mul_le_mul_of_nonneg_left hl h0
  have sq := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (Preorder.le_of_lt hc3) h0)
    (OrderedRing.sq_nonneg (a := 4*z-1))
  apply unscale hc3
  grind

theorem interval_endpoints {x y z : R} (hz : 0 ≤ z) (h3 : 3*z ≤ 1)
    (h0 : x ≤ 0) (h1 : 3*x+y ≤ 0) : x+y*z ≤ 0 := by
  have h := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-3*z by grind) h0
  have k := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hz h1
  rw [← interpolate_z]
  grind

theorem at_zero {x y z : R} (hx : x+y*z > 0)
    (hy : y ≤ 0) (hz : 0 ≤ z) : 0 < x := by
  have h := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hy hz
  grind

theorem at_third {x y z : R} (hx : x+y*z > 0)
    (hy : 0 ≤ y) (hz : 3*z ≤ 1) : 0 < 3*x+y := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left hz hy
  grind

-- For p = 1 or p = 2 this is the midpoint or two-thirds split.
-- The second branch multiplies every untouched coordinate by p. All
-- polynomials used for a child have homogeneous degree, so this is harmless.
theorem split_coverage {p x y : R} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ u v : R, 0 ≤ u ∧ 0 ≤ v ∧ u+v=x+y ∧
      ∀ a b w : R, (1+p)*w = a+p*b → u*w+v*b = x*a+y*b) ∨
    (∃ u v : R, 0 ≤ u ∧ 0 ≤ v ∧ u+v=p*(x+y) ∧
      ∀ a b w : R, (1+p)*w = a+p*b → u*a+v*w = p*(x*a+y*b)) := by
  have ph : 0 ≤ 1+p := by grind
  cases Std.le_total (a := p*x) (b := y) with
  | inl h =>
      left
      refine ⟨(1+p)*x, y-p*x, OrderedRing.mul_nonneg ph hx,
        OrderedAdd.sub_nonneg_iff.mpr h, by grind, ?_⟩
      intro a b w eq
      have h0 := congrArg (fun s => x*s) eq
      grind
  | inr h =>
      right
      refine ⟨p*x-y, (1+p)*y, OrderedAdd.sub_nonneg_iff.mpr h,
        OrderedRing.mul_nonneg ph hy, by grind, ?_⟩
      intro a b w eq
      have h0 := congrArg (fun s => y*s) eq
      grind

theorem nonnegative_power {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero =>
      rw [Semiring.pow_zero]
      exact Preorder.le_of_lt OrderedRing.zero_lt_one
  | succ n ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_nonneg ih hx

omit [Std.LawfulOrderLT R] in
theorem positive_power {x : R} (hx : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero =>
      rw [Semiring.pow_zero]
      exact OrderedRing.zero_lt_one
  | succ n ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_pos ih hx

structure Term where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  coeff : R

def Term.eval (t : Term (R := R)) (u v w x : R) : R :=
  t.coeff * u^t.a * v^t.b * w^t.c * x^t.d

def poly (ts : List (Term (R := R))) (u v w x : R) : R :=
  ts.foldr (fun t total => t.eval u v w x + total) 0

theorem coeff_nonneg {ts : List (Term (R := R))} {u v w x : R}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (h : ∀ t ∈ ts, 0 ≤ t.coeff) : 0 ≤ poly ts u v w x := by
  induction ts with
  | nil =>
      unfold poly
      exact Std.le_refl _
  | cons t ts ih =>
      have ht := h t (List.mem_cons_self ..)
      have hr := ih (fun q a => h q (List.mem_cons_of_mem t a))
      have val : 0 ≤ t.eval u v w x :=
        OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
          (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht
          (nonnegative_power hu t.a)) (nonnegative_power hv t.b))
          (nonnegative_power hw t.c)) (nonnegative_power hx t.d)
      unfold poly at hr ⊢
      rw [List.foldr_cons]
      grind

end Ordered
end Game7.Round5.Algebra

end

-- ==================== r5_contact.lean ====================
section
-- Exact integer data for the local degree-seven polynomial.
-- All coefficients have the common denominator denominator. The constant,
-- three linear terms, and three pure quadratics are stored separately.
-- The 97 other monomials carry their two chosen factors explicitly.
-- The integer inequalities and the ring identity below use this same list.
-- The order estimates below eliminate both large-regime orientations.
-- The graph reduction and the remainder of the tree are separate.
namespace Game7.Round5.Contact

inductive Axis where
  | u | v | w
  deriving DecidableEq

structure Rest where
  first : Axis
  second : Axis
  otherU : Nat
  otherV : Nat
  otherW : Nat
  degreeBound : otherU + otherV + otherW ≤ 5
  coeff : Int

def denominator : Nat := 3750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def constant : Int := -8576002956316576842797568806831542157547402618336573887073041780102749940692373080255632521919837126906340208802181451628818299997161046209872650518250579507914406867786726268036396827623297640918899186992386091559432195643842723725041430940360792822932041

def linear : Axis → Int
  | .u => -9473535715879085829185872210284154605211516423587349744460722602785593566411217428556074784727956613699095214226136232003691294468833265355686140383700295818876109974433566953028270886899991197492089114999446557656390347714313731287111793893168735740000000000000000000000000000000000000000
  | .v => -4687724185186308110894469787342409903609374033026843360492089216143113549959189631528814722019745636508271445571232519537327861013757206559987261338233435812708671539544116158529856939124497675347924328412910381342768281733107768854435802191675925300000000000000000000000000000000000000000
  | .w => -19116123379966017645604735779115466947202589747798858428430017736226917668812556495713972430415858967915330558317448084004958834646906408358126504369038877506154544910028623706214785559145075582856898501153100696428962760171403562996842399211366682500000000000000000000000000000000000000000

def quadratic : Axis → Int
  | .u => -56373159090395761880901075842717599911239081327588552005770742057782815395859994816729658596534054884712805016672153485626157724506709286733809965311762108496733893384425341899675080278558106991347362761283631268370260286261844352779302736679529614050000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | .v => -24873931760636938411586721292405593071546343559008046655789474772875671441214732135003107398423242568096233072741907727322150249453361246875898348882901334572385245622230556361699596466268398599364921904939430740353239032442481628188130873584516833650000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | .w => -29121073853988241439445349928784596363729131230184439159629978302585121406033937977812491371070416740763771145872134970290228795667486235280505420333125031932062232444354347265605476002775468510279431217261717746096482031876098769304694690438704905250000000000000000000000000000000000000000000000000000000000000000000000000000000000

def rest : List Rest := [
  ⟨.w, .w, 0, 0, 1, by decide, 222820679721391602763509489901715439672949929430535233278606364674940437642253215424060613603573703321609412550197566555882655332546184601562002978400814600640647017015542656879351537603386685783133728184400125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 0, 2, by decide, -420247395326415604958751364431254248118432788119664466381881524198659169693204164140409419305939353648700549072948367453868541372308162382267579912727002993202179896375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .v, 0, 0, 0, by decide, -368676641699447076395181359964057013189535573509388542846456070055172679647755971894340694710897445191511033969256085709045516498719716189491987428699629057923457853066515527146043563133339888748306155011393829960081886590876916858153519068256259700000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 1, 0, by decide, -609473219314022493039076428338979589354646363441625140381191286050443241206403869629546228740342620463174757751697811402420544651028484804997026042469739431615574601131949368272803130474771886071995797153698725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 1, 1, by decide, 3837451957411637138491350784809953037726481172184473296586677843198998062930523833665296864267637265335740666963902056128109842941939865539500883653712841170647762246500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 1, 2, by decide, -6682220376440948674507166614312412627572708828066459788426305190948543261955115354526302759952246467248305053777254927031390900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .v, 0, 1, 0, by decide, -220680446932266711136566376664845460351616975615685943826797963063985356206530545684978383520218726502199772342222920759099713387502678175233365956322836063912035077976073099544828551967745308972375765648838225000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 2, 0, by decide, -647284544524023094595223498778834163359032315628740189012852496626689393680746628337168779492302904161232776988535620242363976421542078832467639298798480052668969636650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 2, 1, by decide, 6042756545516920444288046123270440970277567475284716585577602073734484224715245998825540779558915558120033181914079076204997200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 2, 2, by decide, 41274618245367152627165270583438823120264475868037163690486246228346373958194272953200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.v, .v, 0, 1, 0, by decide, -1055982552680930027833039110025865740030389776925932427314943792336709344278943880199478525459141362464715490765131447751248057382951757470313895817646236901285326821472115699321461746431872143471963295027329775000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .v, 0, 2, 0, by decide, -245769367623949316894679705161264356740108005013417023525558902124480283698239513040060422094706107235555730727415650394293178962907234462909575148778737216690459671900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 3, 0, by decide, 43926578767066837786043475442191343897873557379791278125666685676191319900929720502837866885435510811890311717360523100537621800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 3, 1, by decide, -455860774376721859488523743752305031743344735982887431417255500648120017869052368321600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 3, 2, by decide, 797872043037318573566858063076961996417569600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.v, .v, 0, 2, 0, by decide, -16590933857047447243932835149773025368644271500160887367068866816240470548121390181369241668510406326015937681934199818804968233711194947417078692139906543608948091629975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .v, 0, 3, 0, by decide, 72030248994661591972451932985426816458025319325357246808901840994570801523434263711924471756062433436690725980526148748619373200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 4, 0, by decide, 1232115671116685534334136181836485368847492666213284370070787733727616664341455114058400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 4, 1, by decide, -6382976344298548588534864504615695971340556800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.v, .v, 0, 3, 0, by decide, -233324532124826325352443827504999027819042881153497348505770229593433353527617573912973294729065653839213169953545640118688977300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .v, 0, 4, 0, by decide, 457888110971724516451474767281930746996788480510240749268657522472132108930701781387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 0, 5, 0, by decide, 14361696774671734324203445135385315935516252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.v, .v, 0, 4, 0, by decide, -3497708542668592514971895774320469376288914111223331189106549597961762114014523535213200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.v, .v, 0, 5, 0, by decide, -21542545162007601486305167703077973903274379200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 0, 0, 0, by decide, -2801545311321884789550399359277535567461325045486510323616491838794180570279652097547066937626783977096269397613268896181787891916737501008335780358940101442492567612394084810587609111134593626023832983514978777234569081217842864100272795030117694460000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 0, 0, by decide, 61784263773472736065996783208908079892145483790522234604818952546974089833534718376262783579460516318652124814432868768885969607336095310793370185085741646522640415902010696451409992041977586152001870381277545000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 0, 1, by decide, -1215357092110177700789900743734255345459949733363667263152448725755662466747521241553339116880911323253085489730587132447874890010964576958846138044971416938807503068500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 0, 2, by decide, 3805413358257475350852505598604548706338350611355451610533628249190523287373134227555411714225872549727417126804017033073669280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .v, 0, 0, 0, by decide, -396953067347566258288129197106987266871522909969096563647950962028838911896862697442617703412030460687265702621669142200818338723925811826026603578293819302765598532692983207171962042565893872700348419536011793687313083176913514227938447516966652620000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 0, 1, 0, by decide, -1389224037376091253301009601203424472782204101392669685239700550774765857189263509586278809114980881589881417480160853599297539303753278294183868033750671373189801325664628887466254281363780616388789405761968630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 1, 0, by decide, 13793822673893389504428968287617843321979088906147428393573318988164602751996784197633041900623017290982815021358571266880805726191136937783477131347907520738283661042180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 1, 1, by decide, -52199258737680178851543800691556143414168628910214083398904141944849978014455600549668094369157388972700087607201274545422982640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 1, 2, by decide, 78982541727357319418235234026532121701816537671682129503841214209097440106592273504960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .v, 0, 1, 0, by decide, 406153945168255512630089613827708622844984146411936647711037198243236352966872942321211870510026516536211265533384768227030900479926722173678182644953533902015060548239020256866990087913259812724329677629885105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 0, 2, 0, by decide, -37446791911712203031580695769851278112451490786210149491829423552630293953283061388790137120227774066299036960367193607607930489370158122472044296338512670640518360383420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 2, 0, by decide, 281567572259036736808017297833252716738710710934845354600279587357613923247106411075342184632078245794481709359042180889589530640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 2, 1, by decide, -939484226837891939146240726164318115135908413161866114785473572441907601795440735340480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 2, 2, by decide, 638297634429854858853486450461569597134055680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .v, 0, 2, 0, by decide, 4049494411408900510260369601695784491572205935193976231167437940001154176891247681330193796700434056759940528994605858017667988860646265473641588519582126555913089603820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 0, 3, 0, by decide, -344301586890161105400816730437392772205217181338718762431821790268385633520079742555973333856164211150107978245142737404456061840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 3, 0, by decide, 3558555324141492320262563067956395152546933152278327902537494641789989799325126758355520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 3, 1, by decide, -8297869247588113165095323856000404762742723840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .v, 0, 3, 0, by decide, -177126233432735003334791860623184929328506705347077839013319221506958511255812900009510037047181352879486417761068273035474081840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 0, 4, 0, by decide, -3231768500732492143404978275310124013711601305323860955635523577841438473510775311749440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 1, 4, 0, by decide, 30638286452633033224967349622155340662434672640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .v, 0, 4, 0, by decide, -3363204170368814968076687135389697080965206850569235646534232937590980173550889189660160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 0, 5, 0, by decide, -28723393549343468648406890270770631871032505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .v, 0, 5, 0, by decide, -17234036129606081189044134162462379122619503360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 1, 0, 0, by decide, 519375379795130244086277089621742113967262388350772762084243934993791708813359887647048911581669835115516924360849281651562551925054308063470607526405798565853685865855502838147630287156292132733115079287673655000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 0, 0, by decide, -2206632533687005388913445905468686775099289930525160901434140757331628167075262226977552773921646362073890245240667499947832593183507529960872073483455127691295676235450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 0, 1, by decide, 12080874981359211842349010688842907765470236545956427946986102835692615639439866264272147006404713111232725740288155136605232960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 0, 2, by decide, -36642064267969387142369887984461498382349066317853734614092105834464388793648454636240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 0, 1, 0, by decide, -3242830949863381230241270748363655352561046143340032154272925360417696244354457554704155119627180294667350508355311755713175351981957686042493245748438964070761778275648489830007820259215690810300095050891286885000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 1, 1, 0, by decide, 41383056607735106962938965583205983014725346062812642537452153507148371314840318938302762129860994177770629672583346036938195623277835063913467020228877423458664952617420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 1, 0, by decide, -222960019285749045070727272117976040292138583460860173494415612345497666387211370449760438032339863710804059949751737026891999160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 1, 1, by decide, 360997812316809833962894154250309799559481138918670660123773722454610897417657086555840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 1, 2, by decide, 238723225822391144140114837846177197850541760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 0, 2, 0, by decide, -90853514614818648393009057427317019728529916774793996885871868420629643197313687787793935571433702426564782398507166751648906464708537405769249190612454931705899721592090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 1, 2, 0, by decide, 1021126503337798960520190245283656129271918707501141592045331607877810421708457155823762261118537208888761992728414626315995978800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 2, 0, by decide, -2056316901943520164715333627397553032646400249614072110596373839222091806292082875612480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 2, 1, by decide, -2864678709868693729681378054154126374206501120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 0, 3, 0, by decide, -1467102951725763913376372511306096481924686615759233555412799465395158246291692233537663886206974545600336133285383677899605594840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 1, 3, 0, by decide, 7693490414589377133495230652381379519522922049723116854601245482695934890457666476912640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 2, 3, 0, by decide, 10018714839474774918725512216616505496826004480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 0, 4, 0, by decide, -11994354766148780035709523449011707952235208542459352561435056304546616455472995523061040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 1, 4, 0, by decide, 1026392257235660504714028431998785711771828480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 0, 5, 0, by decide, -35237866452138907756623789648923847529067878080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 1, 0, 0, by decide, -803980323289994582915783362732365633532357801571830229967669252215706236289147821447372308764704054755778461725479716976331176864936587975825980689892354813016973298773056191478391816801656404668250677853351325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 2, 0, 0, by decide, 9740325925010206300031599499865156579052160213619981457853153788724880413165904835176760575709784108501839155964889867054764021889141440327352880752732518171822581261900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 3, 0, 0, by decide, -59075105093622487632162065658156015534440813306001993504160078002220986642558404158148911304569374632062679981688567608257714560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 3, 0, 1, by decide, 146568257071877548569479551937845993529396265271414938456368423337857555174593818544960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 1, 1, 0, by decide, -59014331239040133605859284655633779374430916141144544227612150338511972129767626969601100894751648734089185360905819359947111192410911867236445035230497785367596375906100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 2, 1, 0, by decide, 629246696290302421394114612767870161337073888964628436339248871289339439865610003966630370211960880208701602936216317398178509840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 3, 1, 0, by decide, -1556888687314573418398093866910122128889342642786104757394368452618417332892524900697280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 3, 1, 1, by decide, -954892903289564576560459351384708791402167040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 1, 2, 0, by decide, -1308736832142352617772495589240179286980906985911271663231188797309158829180278812897929986530174370241363735269370886281790506640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 2, 2, 0, by decide, 6765988011419247536360728350954305118219467835241593910787223410856520922137710865433600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 3, 2, 0, by decide, 4764250323026952035923215459692961539815169280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 1, 3, 0, by decide, -10796184964354147594269269976585469640326510466018557325721484623837804671913740866946560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 2, 3, 0, by decide, 1664689891665515363567514882460355308905884160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 1, 4, 0, by decide, -25281702365570145141146513549538430402865944320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 2, 0, 0, by decide, -5898088903886607605369501486230960210374487761611488826884682781438930609649917202505459265601287069526162871920686867205187997322361171025367089311578970548517222061575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 3, 0, 0, by decide, 66685931810137438333867076855365112947117514528712896725227334500602033217304672613259734733021119731517514235296601674405053120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 4, 0, 0, by decide, -219852385607816322854219327906768990294094397907122407684552635006786332761890727817440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 2, 1, 0, by decide, -347405197890432248797336373344025565003193967765487719657502811808043252201987917612675535050511381057949150325486050898832137140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 3, 1, 0, by decide, 1714853770769288057234564334963186372292975718129469016402050881036612213105709447707200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .w, 4, 1, 0, by decide, 1432339354934346864840689027077063187103250560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 2, 2, 0, by decide, -3811461500883202585126319267975872793557423648333692849095862245420867888008381527433840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 3, 2, 0, by decide, -3487655054167242318216242558769822345547057920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 2, 3, 0, by decide, -4183407526589495690764561306153418039406734400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 3, 0, 0, by decide, -23497115056131637894906527484656553884485288380022782778586987583264185501559268946938382149082330760414977120700206235826240800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 4, 0, 0, by decide, 146568257071877548569479551937845993529396265271414938456368423337857555174593818544960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 3, 1, 0, by decide, -597945437498881792217599856329906164664930751933717048635297365081903217737433907070720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.w, .u, 4, 1, 0, by decide, -954892903289564576560459351384708791402167040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 3, 2, 0, by decide, 949785806579129153120918702769417582804334080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 4, 0, 0, by decide, -36642064267969387142369887984461498382349066317853734614092105834464388793648454636240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨.u, .u, 4, 1, 0, by decide, 238723225822391144140114837846177197850541760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]

-- The radii are (1,1,6)/2000. For a term with d remaining factors,
-- bound its contribution to each chosen square with denominator
-- 2 * denominator * 2000^5, using twice the absolute product bound.
def Rest.weight (t : Rest) : Nat :=
  t.coeff.natAbs * 6 ^ t.otherW *
    2000 ^ (5 - (t.otherU + t.otherV + t.otherW))

def Rest.penalty (t : Rest) (i : Axis) : Nat :=
  (if t.first = i then t.weight else 0) +
  (if t.second = i then t.weight else 0)

def totalPenalty (i : Axis) : Nat :=
  rest.foldr (fun t acc => t.penalty i + acc) 0

def squareNumerator (i : Axis) : Int :=
  2 * 2000^5 * quadratic i + (totalPenalty i : Int)

def squareDenominator : Int := 2 * (denominator : Int) * 2000^5

theorem denominator_pos : 0 < denominator := by decide

theorem term_count : rest.length + 7 = 104 := by decide

theorem all_quadratics (i : Axis) :
    200 * squareNumerator i ≤ -squareDenominator := by
  cases i <;> decide

theorem completed_square :
    constant * (denominator : Int) +
      50 * (linear .u * linear .u + linear .v * linear .v + linear .w * linear .w) < 0 := by
  decide

theorem contact_scale : 6400 * denominator = 24 * (10^42)^8 := by decide

-- With S = 10^42, the row uses integer b,c,e scaled by S.
-- Its value is 24*S^8 times the normalized contact polynomial.
variable {R : Type} [Lean.Grind.CommRing R]
attribute [local instance high] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast Lean.Grind.Semiring.ofNat

def contactRow (u v w : R) : R :=
  let s : R := 1000000000000000000000000000000000000000000
  let t : R := 500000000000000000000000000000000000000000
  let k : R := 67098629737746009803239156131623043189237364878660144933366052327035560033000000000
  let p : R := 664893369197765477972381719230801663681308
  let b := 197451142513243723345465815369645610898070 + 4*s*u
  let c := 277298619953544423880886836360507026641929 + 4*s*v
  let e := 43599284052849735253003508996913001108163 + s*(w-u+v)
  let a := s-b-c
  let y := c-e
  let m := t-y
  let n := a-m
  let r := t-c
  let left := 4*m*y+y*y-4*k
  let right := 4*(n+b)*e+4*n*b-e*(c+y)-4*k
  let initial := 4*r*c+4*(a-t)*b-c*c-4*k
  let f3 := e*left+y*right
  let f4 := c*s*left+2*m*y*initial
  let z3 := -c*e*y
  let z13 := 3*z3-4*e*y*(s-3*c)
  let z4 := s*c*y*y-2*m*y*c*c
  3*(s+p)*z4*f3-(3*s*z3+p*z13)*f4


def asRing (n : Int) : R := @Int.cast R Lean.Grind.Ring.intCast n

def coordinate (u v w : R) : Axis → R
  | .u => u
  | .v => v
  | .w => w

def Rest.eval (t : Rest) (u v w : R) : R :=
  asRing t.coeff * coordinate u v w t.first * coordinate u v w t.second *
    u ^ t.otherU * v ^ t.otherV * w ^ t.otherW

def collected (u v w : R) : R :=
  asRing constant +
    (asRing (linear .u) * u + asRing (linear .v) * v + asRing (linear .w) * w) +
    (asRing (quadratic .u) * u^2 + asRing (quadratic .v) * v^2 + asRing (quadratic .w) * w^2) +
    rest.foldr (fun t a => t.eval u v w + a) 0

theorem row_identity (u v w : R) :
    contactRow u v w = 6400 * collected u v w := by
  simp only [collected, rest, List.foldr_cons, List.foldr_nil, Rest.eval, coordinate,
    linear, quadratic, constant, asRing]
  unfold contactRow
  grind

end Game7.Round5.Contact
namespace Game7.Round5.Contact
open Lean.Grind
attribute [local instance high] Semiring.natCast Ring.intCast Semiring.ofNat
variable {R : Type} [Lean.Grind.CommRing R]
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

def Bounded (x a : R) : Prop := -a ≤ x ∧ x ≤ a

theorem bound_mul {x a y b : R} (hx : Bounded x a) (hy : Bounded y b) :
    Bounded (x*y) (a*b) := by
  unfold Bounded at *
  have u : 0 ≤ a+x := by grind
  have v : 0 ≤ a-x := by grind
  have p : 0 ≤ b+y := by grind
  have q : 0 ≤ b-y := by grind
  have h1 := OrderedRing.mul_nonneg u p
  have h2 := OrderedRing.mul_nonneg v q
  have h3 := OrderedRing.mul_nonneg u q
  have h4 := OrderedRing.mul_nonneg v p
  constructor <;> grind

theorem bound_pow {x a : R} (hx : Bounded x a) (n : Nat) :
    Bounded (x^n) (a^n) := by
  induction n with
  | zero =>
      rw [Semiring.pow_zero, Semiring.pow_zero]
      unfold Bounded
      grind
  | succ n ih =>
      rw [Semiring.pow_succ, Semiring.pow_succ]
      exact bound_mul ih hx

theorem bound_int (n : Int) : Bounded (asRing n : R) (n.natAbs : R) := by
  have h1 := OrderedRing.nonneg_intCast_of_nonneg (R := R) ((n.natAbs : Int) - n) (by omega)
  have h2 := OrderedRing.nonneg_intCast_of_nonneg (R := R) ((n.natAbs : Int) + n) (by omega)
  rw [Ring.intCast_sub, Ring.intCast_natCast] at h1
  rw [Ring.intCast_add, Ring.intCast_natCast] at h2
  unfold asRing Bounded
  grind

theorem product_split (x y : R) : Bounded (2*x*y) (x^2+y^2) := by
  have a := OrderedRing.sq_nonneg (a := x+y)
  have b := OrderedRing.sq_nonneg (a := x-y)
  unfold Bounded
  grind

def Rest.tailScaled (t : Rest) (u v w : R) : R :=
  asRing t.coeff * (2000*u)^t.otherU * (2000*v)^t.otherV * (2000*w)^t.otherW *
  2000^(5-(t.otherU+t.otherV+t.otherW))

theorem tail_bound (t : Rest) {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    Bounded (t.tailScaled u v w) (t.weight : R) := by
  have h : Bounded (2000 : R) 2000 := by
    unfold Bounded
    grind
  have z := bound_mul (bound_mul (bound_mul (bound_mul (bound_int t.coeff)
    (bound_pow hu t.otherU)) (bound_pow hv t.otherV)) (bound_pow hw t.otherW))
    (bound_pow h (5-(t.otherU+t.otherV+t.otherW)))
  simp only [Semiring.one_pow, Semiring.mul_one] at z
  unfold Rest.weight Rest.tailScaled
  rw [Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_pow, Semiring.natCast_pow]
  have h6 : ((6 : Nat) : R) = 6 := Semiring.natCast_eq_ofNat 6
  have h2000 : ((2000 : Nat) : R) = 2000 := Semiring.natCast_eq_ofNat 2000
  rw [h6, h2000]
  exact z

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] in
theorem factor_term (t : Rest) (u v w : R) :
    2*2000^5 * t.eval u v w =
    t.tailScaled u v w * (2 * coordinate u v w t.first * coordinate u v w t.second) := by
  have pow : (2000 : R)^t.otherU * 2000^t.otherV * 2000^t.otherW *
      2000^(5-(t.otherU+t.otherV+t.otherW)) = 2000^5 := by
    rw [← Semiring.pow_add, ← Semiring.pow_add, ← Semiring.pow_add,
      Nat.add_sub_of_le t.degreeBound]
  unfold Rest.eval Rest.tailScaled
  rw [CommSemiring.mul_pow, CommSemiring.mul_pow, CommSemiring.mul_pow, ← pow]
  grind

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] in
theorem penalty_identity (t : Rest) (u v w : R) :
    (t.weight : R) * (coordinate u v w t.first ^ 2 + coordinate u v w t.second ^ 2) =
    (t.penalty .u : R)*u^2 + (t.penalty .v : R)*v^2 + (t.penalty .w : R)*w^2 := by
  cases t with
  | mk a b i j k h c =>
    cases a <;> cases b <;> simp [Rest.penalty, coordinate, Semiring.natCast_add,
      ] <;> grind

theorem single_term (t : Rest) {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    2*2000^5 * t.eval u v w ≤
    (t.penalty .u : R)*u^2 + (t.penalty .v : R)*v^2 + (t.penalty .w : R)*w^2 := by
  rw [factor_term, ← penalty_identity]
  exact (bound_mul (tail_bound t hu hv hw) (product_split _ _)).2

def cost (ts : List Rest) (i : Axis) : Nat := ts.foldr (fun t n => t.penalty i + n) 0

def evaluate (ts : List Rest) (u v w : R) : R :=
  ts.foldr (fun t x => t.eval u v w + x) 0

theorem many_terms (ts : List Rest) {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    2*2000^5 * evaluate ts u v w ≤
    (cost ts .u : R)*u^2 + (cost ts .v : R)*v^2 + (cost ts .w : R)*w^2 := by
  induction ts with
  | nil =>
      simp only [evaluate, cost, List.foldr_nil]
      grind
  | cons t ts ih =>
      have current := single_term t hu hv hw
      unfold evaluate cost at *
      simp only [List.foldr_cons, Semiring.natCast_add]
      grind

theorem asRing_mono {x y : Int} (h : x ≤ y) : (asRing x : R) ≤ asRing y := by
  have step := OrderedRing.nonneg_intCast_of_nonneg (R := R) (y-x) (by omega)
  rw [Ring.intCast_sub] at step
  exact OrderedAdd.sub_nonneg_iff.mp step

theorem square_cap (i : Axis) :
    200 * (2 * 2000^5 * (asRing (quadratic i) : R) + (totalPenalty i : R)) ≤
      -(2 * 2000^5 * (denominator : R)) := by
  have h := asRing_mono (R := R) (all_quadratics i)
  simp only [asRing, squareNumerator, squareDenominator, Ring.intCast_neg,
    Ring.intCast_mul, Ring.intCast_add, Ring.intCast_natCast, Ring.intCast_pow] at h
  unfold asRing
  grind

theorem constant_cap :
    (asRing constant : R) * (denominator : R) + 50 *
      ((asRing (linear .u) : R)^2 + (asRing (linear .v) : R)^2 + (asRing (linear .w) : R)^2) < 0 := by
  have h := OrderedRing.neg_intCast_of_neg (R := R) _ completed_square
  simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast] at h
  unfold asRing
  grind

theorem complete_one {B D Q : R} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hQ : 200*Q ≤ -(B*D)) (x l : R) :
    200*D*(B*l*x + Q*x^2) ≤ 10000*B*l^2 := by
  have h1 := OrderedRing.mul_nonneg hB (OrderedRing.sq_nonneg (a := D*x-100*l))
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hQ
    (OrderedRing.mul_nonneg hD (OrderedRing.sq_nonneg (a := x)))
  grind

theorem combine_caps {B D p q r a x y z u v w f : R}
    (hB : 0 < B) (hD : 0 ≤ D)
    (hp : 200*p ≤ -(B*D)) (hq : 200*q ≤ -(B*D)) (hr : 200*r ≤ -(B*D))
    (ha : a*D + 50*(x^2+y^2+z^2) < 0)
    (hf : B*f ≤ B*a + (B*x*u+p*u^2)+(B*y*v+q*v^2)+(B*z*w+r*w^2)) :
    f < 0 := by
  have h0 := Preorder.le_of_lt hB
  have t1 := complete_one h0 hD hp u x
  have t2 := complete_one h0 hD hq v y
  have t3 := complete_one h0 hD hr w z
  have neg := OrderedRing.mul_neg_of_pos_of_neg hB ha
  have upper := OrderedRing.mul_le_mul_of_nonneg_left hf hD
  apply LinearOrder.lt_of_not_le
  intro bad
  have pos := OrderedRing.mul_nonneg hD (OrderedRing.mul_nonneg h0 bad)
  grind

theorem collected_negative {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    collected u v w < 0 := by
  have cap := many_terms rest hu hv hw
  have hB : (0 : R) < 2*2000^5 := by grind
  have hD : 0 ≤ (denominator : R) := OrderedRing.natCast_nonneg
  apply combine_caps (u := u) (v := v) (w := w) hB hD (square_cap .u) (square_cap .v)
    (square_cap .w) constant_cap
  unfold collected totalPenalty
  unfold evaluate cost at cap
  grind

theorem contact_negative {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    contactRow u v w < 0 := by
  rw [row_identity]
  exact OrderedRing.mul_neg_of_pos_of_neg (by grind) (collected_negative hu hv hw)

end Game7.Round5.Contact


namespace Game7.Round5.Contact
open Lean.Grind
attribute [local instance high] Semiring.natCast Ring.intCast Semiring.ofNat
variable {R : Type} [Lean.Grind.CommRing R]

structure Monomial where
  i : Nat
  j : Nat
  k : Nat
  degreeBound : i+j+k ≤ 7
  coeff : Int

def Monomial.weight (t : Monomial) : Nat :=
  t.coeff.natAbs * 6^t.k * 2000^(7-(t.i+t.j+t.k))

def Monomial.eval (t : Monomial) (u v w : R) : R :=
  asRing t.coeff * u^t.i * v^t.j * w^t.k

def limitSum (ts : List Monomial) : Nat :=
  ts.foldr (fun t s => t.weight+s) 0

def polyTail (ts : List Monomial) (u v w : R) : R :=
  ts.foldr (fun t s => t.eval u v w + s) 0

section Ordered
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

theorem bound_monomial (t : Monomial) {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    Bounded (2000^7 * t.eval u v w) (t.weight : R) := by
  have h : Bounded (2000 : R) 2000 := by
    unfold Bounded
    grind
  have z := bound_mul (bound_mul (bound_mul (bound_mul (bound_int t.coeff)
    (bound_pow hu t.i)) (bound_pow hv t.j)) (bound_pow hw t.k))
    (bound_pow h (7-(t.i+t.j+t.k)))
  simp only [Semiring.one_pow, Semiring.mul_one, CommSemiring.mul_pow] at z
  have pow : (2000 : R)^t.i * 2000^t.j * 2000^t.k *
      2000^(7-(t.i+t.j+t.k)) = 2000^7 := by
    rw [← Semiring.pow_add, ← Semiring.pow_add, ← Semiring.pow_add,
      Nat.add_sub_of_le t.degreeBound]
  have h6 : ((6 : Nat) : R) = 6 := Semiring.natCast_eq_ofNat 6
  have h2000 : ((2000 : Nat) : R) = 2000 := Semiring.natCast_eq_ofNat 2000
  unfold Monomial.eval Monomial.weight
  rw [Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_pow, Semiring.natCast_pow,
    h6, h2000, ← pow]
  unfold Bounded at *
  grind

theorem tail_lower (ts : List Monomial) {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    -(limitSum ts : R) ≤ 2000^7 * polyTail ts u v w := by
  induction ts with
  | nil =>
      simp only [limitSum, polyTail, List.foldr_nil]
      grind
  | cons t ts ih =>
      have one := (bound_monomial t hu hv hw).1
      unfold limitSum polyTail at *
      simp only [List.foldr_cons, Semiring.natCast_add]
      grind

theorem positive_data {c : Int} {ts : List Monomial} {u v w : R}
    (sign : (limitSum ts : Int) < 2000^7*c)
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    0 < asRing c + polyTail ts u v w := by
  have lower := tail_lower ts hu hv hw
  have pos := OrderedRing.pos_intCast_of_pos (R := R) (2000^7*c-(limitSum ts : Int)) (by omega)
  rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_pow, Ring.intCast_natCast] at pos
  apply LinearOrder.lt_of_not_le
  intro bad
  have neg := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
    (show (0 : R) ≤ 2000^7 by grind) bad
  unfold asRing at neg
  grind

end Ordered

def firstMarginConstant : Int := 339661735759902568361765084610779984417592233456175309844868735543333197754652248713558098565664570684076833398374969622331903415540647595135423284556111490516418333778634201503547290624121911188307413210092305471033723966658167141536082112374249271066171416194529892452842935080560983124566384109821261650497217852360405067371985536
def firstMarginTerms : List Monomial := [
  ⟨0, 0, 1, by decide, -73447984449476994567632035195248036343385935421432475963124060418641865226276641698892295589325504851577558653347985220267534463862009250545242281362576320888011777846584512657035247427341113446069237515298640910896847875656022709664172312570651325500061424045253380844514539867521852141787520000000000000000000000000000000000000000000⟩,
  ⟨0, 0, 2, by decide, 14601360409287408631871287410138409920488743867410172098872100552191622152692420650232333422813570490003098850238704696191588238372585159449397831603244097972714487363292127223083558632113032505779035878877909729997346445246273143135881161912437152672000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 0, 3, by decide, 769086309821138543970070314083961225390532725032658895330382987584167886295256859470636133586367180629474085305484010898592054652468933202921307875663959092535439661118941734689117096726821690958758720530282112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 1, 0, by decide, 49169583412999396899178048203605149326636334849047728370822181240508167962247104936195566867772512940208529876908897421329832901513553518092806389492298708054863678799029449676929704294810959178750612235624499649466988518630302974838174937586882994003594795839566635073488437282155763144400512000000000000000000000000000000000000000000⟩,
  ⟨0, 1, 1, by decide, -1055300037338093304920796357029609688418261322429888557772564826153558943283285724401559736498859174002486796896764901540398424343080118746140083115243888604291496854492463973779437590335545413133540085427751587179242080953656771332029628251120660262848000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 1, 2, by decide, 1778645688941194975721506268972651063218963408012290973698009544016849333939847786922183479757563982984472762185740430065481029054703154977905917484772899481104434036816663636276722589535132965887924166762234368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 1, 3, by decide, 17293041933216089763090778543541413766392078201957471191252461827770356303273173238603558785194456762491127604343689405114311980777361542745055299476121912027888022943488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 2, 0, by decide, 1424206541199229889153504055133036924116772785770467833948324529318111316873634173105246201558444301531423522107492484468665468989959586925573201395832328987341743916648207704384180846570625650407888542831724348061344444849209975085576113272994110068384000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 2, 1, by decide, -421368792983795435596636580953366043680380281041150318579751857644781947200063610846089069896887970587940985098599247221597822373723650062834259548338915271957080612383414459492631038872402086049248141557638016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 2, 2, by decide, -56550542892552987932221583226612642132163078015020105525019031586187252702439343969045743339725051827673227075718155188105911575832357873034870019087574564611131115935488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 2, 3, by decide, -79344929238572199172424187396405866643251712747487318043702635005850786013772431303666548988960384629546317901707745472662251008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 3, 0, by decide, 6304898974785858786863299588053305125336919174815098583128063851383673886776170991431915303771562590583136507928498918070549831861607023964675987413130563093454384698779631142131159440072931797291820739314260224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 3, 1, by decide, 49022003783666467114544538490902685285586861440997452837184104329466330998928336202164169032275474293683888422782936239271797628941978677144148763561902489630337180810496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 3, 2, by decide, -154651337095552107435067717692526795764356796044051696261390266757335768003155136274041915760962415963699974247004144283592817152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 3, 3, by decide, -550909069663720622690443930117423700866117646622196676540654370430721062448037213356032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 4, 0, by decide, -101524020614915644117050831854079402627810982697663927723462533752416597378405197005238377349892693296755739487937059000527248459133206387925972581633846237041125464470784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 4, 1, by decide, 1089357325646297426634144308186286988197395880847438070461497041504502054831062244407282389253584300703303755209618637261797154304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 4, 2, by decide, 3065832839788771196513531683681498920248975566357112112592495577345528933912952891318272000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 4, 3, by decide, 4085104860351071096662313282954045421657956352000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 5, 0, by decide, -750831228912493319737577781795440906305256143289915865886145739820683964565893393513890786765277829584855074890129299376259386880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 5, 1, by decide, -2987732780699991629385490367078686622298999834733043640823347406421550004058132828749824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 5, 2, by decide, -20425524301755355483311566414770227108289781760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 6, 0, by decide, -3754752335078509067823327938726990491958604134215567824264749975215641706945172775002112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 6, 1, by decide, 12255314581053213289986939848862136264973869056000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 7, 0, by decide, 36765943743159639869960819546586408794921607168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 0, 0, by decide, 93011182378082329366597963447015887031141211838847662396123038112430804483877239943059613438071351935248465869779635509104582721467808836985130453222587044927809598168315472535154134382870383557152433422343300116383711943487458340039168303460156063742693867980717522083806616145656986782656896000000000000000000000000000000000000000000⟩,
  ⟨1, 0, 1, by decide, -1388117410014704786792554650655174736197339314579551915524483591085377305797996683209218974950297432081845728865700749428465284716829380471365377394076532013182312974958097618420023921198887458871831848408784575616134898841171488384554256394585071264064000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 0, 2, by decide, 7515149186398873201464658408323449626803968700545813089786447861827397464110052965414895874822690682703513685491966855571204776959384479075226539819702381666732079249155389717773887019917802184403124391504690816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 0, 3, by decide, -18681304445234786954509413947150652771090212772311093183540501522014085623990648257579815006120543524981929509214544047196765504093610802637063405514086757973565019323008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 1, 0, by decide, 1712331617129806719354298502020157307553912392570357781004871602692726377192265430133009987241551650785658650550164783882749546409818148173780053725092827411093376192722486351669161838082796252562096548483250115355810702371496667466830937937589248839104000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 1, 1, by decide, -36781176282979780568540910701231111102766828993783573397065525408380256410275403820054768429522800513716629401634652608554357493247092723639397896324267004036599107984412305790758181590156910252874726039299190784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 1, 2, by decide, 107812987814741873487097204400126538719792644252976562087159405577027923434817680346470259591241547432424799360917874564523822837283554773153234869285295550530148492525952000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 1, 3, by decide, -166716245712956366791019634723874016821207957160205048272608424892189408956488538324871144806770267408989038016273246734037295104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 2, 0, by decide, 10012134127485482631293503801749689968535240941870099710803155643455089890776181341246867527248321328372355615422705555462245212160764646257430687509147455471700767899905828606675883377528275136650121083153577344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 2, 1, by decide, 140602113438301437928910241249615345702898044532603340208026849402828858892149816130909322729780577269467632186337195489805960122589388855194143913336512900308953177182848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 2, 2, by decide, -305700539055584052753245750797707709953073468590707146898207669414939102309938281904865552326430073133036617581941587703345896960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 2, 3, by decide, 66844710154815245275117123715822760882154073342405369961372663572567019598102744406016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 3, 0, by decide, -87848028568302455471161424336782857902420305235600322094967957339135736191693541040714549484057396170257593592877640645594321553400659345986976151316554894598914847349120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 3, 1, by decide, 2669797965033125477770185262394822163313893885948309844206727257912994077048046205770799902770502112925098799298014365691684533248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 3, 2, by decide, 563771065685024252509260942755134784299939945898909111851035770223642166682137817868288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 3, 3, by decide, 24510629162106426579973879697724272529947738112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 4, 0, by decide, -4877492874630949765979343091822343478195319913561346261093898540404958099807530518705629000907420217334581104581194673154797366784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 4, 1, by decide, 1793580268752344100239481108931807380332429478508828901287259311393688206932641602881536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 4, 2, by decide, -134808460391585346189856338337483498914712559616000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 5, 0, by decide, -12792206948714440932783667773758716719324585033471932467612119838675308563408519026968576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 5, 1, by decide, 114382936089829990706544771922713271806422777856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 6, 0, by decide, 208340347877904625929777977430656316504555773952000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 0, 0, by decide, -333436133855301638329238805438084341399944883854537309850153743283714325964313095996529955057504047255344315425216929591240625380114928029724624306474934971134247181755492816335952260407985451491871250320532027681242285811764871143262597176833071830624000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 0, 1, by decide, 7397636654074108358696830358994259094967433240353090875061302068756070479002558340175063068383182535005273001508954206533338083316011608823913756251660826252252050438911717549690471153667873953427769815194052992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 0, 2, by decide, -79998642236072615260402322604781527657452412507426141653564472572075088611458667758128476474601981158100864180884083656346883165151751718933855574728216607733020632777088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 0, 3, by decide, 262964633581063264059432586172711510667885868194414800556215828380830093512780959200161930653351541043338870636339175985235114368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 1, 0, by decide, -32241576117648360169898326789363417338588164139209908346037319539624705371296300208206343563083353653141326115952117023410903032558481716283857175761516823588025112877916930508321635216179045336914946321865601024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 1, 1, by decide, 789283532779335630414398687879346025651267051822768137198136206762238328781378783523414297253850556495983465155097384049745394615026624786715154242584573071091085640691200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 1, 2, by decide, -2969692490381165675799710583129096654952692013798718419780531027349007648592038695125986906812576952915151613745870442718298088832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 1, 3, by decide, -229126314790842335268301050706612820988114368767304434193381601959994711877157209211904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 2, 0, by decide, -1016284772560482449900506281474893418755184673233946483887021356706639199058885363592028989643241443200258692243706276292898514385286379865559689392280281571930416682173568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 2, 1, by decide, 7495570784061255357998209957729129152828547294052354337000217336854901084117075565334293070761769742667410854773986047651341426304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 2, 2, by decide, 7960794636347599814842980452216843299794937556502613950361196693279565619718745252695040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 2, 3, by decide, 23979562667720800999132927942893852017849161728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 3, 0, by decide, -7477434819124254938964076053043041732454231403460910521103283369760837929360710087453173152976180341704523227268673559351495174784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 3, 1, by decide, -37461902629888808255229630069706519011683743712900119919125070776019469776512022435503104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 3, 2, by decide, -142284176523167929252274712392871850570799241216000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 4, 0, by decide, 41836301612032982654323449089831997261171735205989483342268603248798285864695744100807680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 4, 1, by decide, 22427148394747749187255122166165054968260044800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 5, 0, by decide, 582168370937210773118767243711033667437117495296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 0, 0, by decide, -6009735451084305994252932410523696350743369680540388822192868821309201137775017628961026196151470257556623409030819671768725377238547666355732361861883369286756917120849727790014242075709165270975460985574923904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 0, 1, by decide, 113773660592827684159299474957129876731003295642980710953658227771656076317289206500020885090700740862310921795845036758496548391815700996985619872127743490812007308857984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 0, 2, by decide, -309167761122477011283371341686732848474815255391895983823602195592787448745321134675525816465501610698011664146502333958070008960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 0, 3, by decide, -938036845260016310844669132402214358588136097737055606120757909362288353117400438687744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 1, 0, by decide, -464380958160406245522389706148085276597671225321573896372465731482246987583111050438406796997186172923703799141667757367237142212602998502967653696979194505866677612217984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 1, 1, by decide, 861618575974834245809697508490153510643592574710065639597548574279828558800324090722486085076722426366414485867007209672107363072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 1, 2, by decide, 16630834835856567460320151258741677775624045472760095906529584436634427824590373124854784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 1, 3, by decide, 6111314581053213289986939848862136264973869056000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 2, 0, by decide, 1237947352325506946736640410112236809344139080362765369543748981778144475937262077232232005788402223695718474546007531825414591872000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 2, 1, by decide, -84324986421594732751581879853092935173076168474439763196506853384933089244525076843165696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 2, 2, by decide, -61578841467024185060684229941176055691785005056000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 3, 0, by decide, 123893521487836843085791349404867382668711768178622222971231222275187111844697454514260992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 3, 1, by decide, -16128107345249487685306913551739797773114077184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 4, 0, by decide, 531545813338604004995664639714469260089245808640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 0, 0, by decide, -15093713911520281944387738405197696302460670363243476116553253677566902081839890484312593609978216179228128105746409054952899722570338475414700891885440125105421656757888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 0, 1, by decide, -170558378498235769611555075144668835054027093799452434021443093956915383047700608249434159029051401733993283616012860039565325184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 0, 2, by decide, 2814110535780048932534007397206643075764408293211166818362273728086865059352201316063232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 1, 0, by decide, 2274790160119287796781032709362817161130307396248857828455590877961368498748203142728371966542624793957726165895136479780228020864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 1, 1, by decide, -32574290727340607914835399365363517088283747839218278510479024067388871513549274622073856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 1, 2, by decide, -18333943743159639869960819546586408794921607168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 2, 0, by decide, 76297347075092317691463782277160269112399076844594743876184284028080956605208228846064640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 2, 1, by decide, 51218994930885967123969676053670555330022524928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 3, 0, by decide, 133901654706310990357607746246887375813965580288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨5, 0, 0, by decide, 216761506039649516835493830658690172860956480996933617288829461168872738280240783724798044841201471388666077126176018012400219776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨5, 0, 1, by decide, -2814110535780048932534007397206643075764408293211166818362273728086865059352201316063232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨5, 1, 0, by decide, 16172582206274882789783549157328452133647816735225487038142821232714438400836058706430976000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨5, 1, 1, by decide, 18333943743159639869960819546586408794921607168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨5, 2, 0, by decide, -13619716131582583062418374055388351656086681600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨6, 0, 0, by decide, 938036845260016310844669132402214358588136097737055606120757909362288353117400438687744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨6, 1, 0, by decide, -6111314581053213289986939848862136264973869056000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]

theorem firstMargin_check :
    (limitSum firstMarginTerms : Int) < 2000^7 * firstMarginConstant := by decide

def secondMarginConstant : Int := 10848461419500862234790920008009454639779788761238194036547956115308295566595234332679987921632997785909712401060935304465848850739330769826383022584258205532062223041594637302646014641392726781916394585330400
def secondMarginTerms : List Monomial := [
  ⟨0, 0, 1, by decide, -1856607156346350634121371566705713424102028223902441028122191928591747963915706263199006145586084390332764490162516996487044363547957371580531099842982004046276309322624000000000000000000000000000000000000000000⟩,
  ⟨0, 0, 2, by decide, 6334541313292424755536306457388481046566078054883548532133319876882106422049592612434281194018110322541132494615754783387784264000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 1, 0, by decide, 989720498227294029310510460401813407458019085971438635641861174251932174296743681833572981817731310115747254765717326158165118247540243034269435791697439654383943639168000000000000000000000000000000000000000000⟩,
  ⟨0, 1, 1, by decide, -38573203668112804047660751807601467316097047068716933403043621441919387162403011881545004155775633039584879751672523618991055408000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 1, 2, by decide, 139426983472826552761456847926861029745043776380207390784283496921325433693742545955648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 2, 0, by decide, 32467595601659156052907713382223377107348285677384363789856941536975946841229114932929767947394278715540752346147807654832768520000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 2, 1, by decide, -238424733020400826770591616376438796134542990388785944081907493453016578079149456125824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 2, 2, by decide, 925786924758811316509532385600040476274272384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 3, 0, by decide, 276330950725856092681632610388938166241259028301708699699729575819197854117757307140416000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 3, 1, by decide, -2490892903289564576560459351384708791402167040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 4, 0, by decide, -859403612960608118904413416246237912261950336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 0, 0, by decide, -730086303311086224419440252152901173457023540847610880233767041944283339162384720434985312711480549596378606353254349476974558184948847732507144406762292748947579523712000000000000000000000000000000000000000000⟩,
  ⟨1, 0, 1, by decide, 3612639362981666907578736255930484202655315152946280143771036108021107067736687561561364367489780612690522685076132452688992112000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 0, 2, by decide, -58627302828751019427791820775138397411758506108565975382547369335143022069837527417984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 1, 0, by decide, -48570635724789856096563193482533897615482682100896649867641799262474112066625158097551965090023821202150062911114383425401865680000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 1, 1, by decide, 630993252727869372674156172903706596405579579678219358902491233136053541181935706320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 1, 2, by decide, 381957161315825830624183740553883516560866816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 2, 0, by decide, -875605063314617316673199079451106867455933125873732852871596106464040084835252721987840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 2, 1, by decide, -58211957061506520101853931569336630255789312000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 3, 0, by decide, -6326807225921216237808826832492475824523900672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 0, 0, by decide, -9947180676274091663115042713318965249221393207829828675904355984903213489786280173995645561507890935231655179691887236076776376000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 0, 1, by decide, 117254605657502038855583641550276794823517012217131950765094738670286044139675054835968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 1, 0, by decide, -770420236200695925435613020830567626150623356058426749686774730057378974875678252275648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 1, 1, by decide, -763914322631651661248367481107767033121733632000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 2, 0, by decide, -867574967697304796407678454030703846018483072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 0, 0, by decide, -58627302828751019427791820775138397411758506108565975382547369335143022069837527417984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 1, 0, by decide, 381957161315825830624183740553883516560866816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]

theorem secondMargin_check :
    (limitSum secondMarginTerms : Int) < 2000^7 * secondMarginConstant := by decide


-- Integer coordinates for the two possible orientations of the large regime.
def scale : R := 1000000000000000000000000000000000000000000
def halfScale : R := 500000000000000000000000000000000000000000
def rhoScaled : R := 664893369197765477972381719230801663681308
def costScaled : R := 67098629737746009803239156131623043189237364878660144933366052327035560033000000000
def bCoord (u : R) : R := 197451142513243723345465815369645610898070 + 4*scale*u
def cCoord (v : R) : R := 277298619953544423880886836360507026641929 + 4*scale*v
def eCoord (u v w : R) : R := 43599284052849735253003508996913001108163 + scale*(w-u+v)
def sideA (b c : R) : R := scale-b-c
def cutM (c e : R) : R := halfScale-(c-e)
def cutN (b c e : R) : R := sideA b c-cutM c e
def cutN0 (b c : R) : R := sideA b c-halfScale

def weightA (c e : R) : R := 3*(scale+rhoScaled)*c*(scale*(c-e)-2*cutM c e*c)
def weightB (c e : R) : R := e*(3*scale*c+rhoScaled*(3*c+4*(scale-3*c)))

def factorH (b c e : R) : R :=
  weightA c e * cutN b c e + 2*weightB c e *cutM c e *cutN0 b c

def coeffH (b c e : R) : R := (c-e)*b*factorH b c e

def coeffG (indep : Bool) (b c e : R) : R :=
  let m := cutM c e
  let n := cutN b c e
  let q := cutN0 b c
  if indep then (c-e)*b^2*(weightA c e+2*weightB c e*m)
  else weightA c e*(e*m^2+(c-e)*n^2) +
    weightB c e*(scale*c*m^2+2*m*(c-e)*q^2)

def marginFalse (b c e : R) : R :=
  4*sideA b c*coeffH b c e - (scale-c)*coeffG false b c e

def marginTrue (b c e : R) : R :=
  4*factorH b c e - (scale-c)*(weightA c e+2*weightB c e*cutM c e)


theorem firstMargin_identity (u v w : R) :
    marginFalse (bCoord u) (cCoord v) (eCoord u v w) =
      asRing firstMarginConstant + polyTail firstMarginTerms u v w := by
  simp only [polyTail, firstMarginTerms, List.foldr_cons, List.foldr_nil, Monomial.eval,
    firstMarginConstant, asRing]
  unfold marginFalse
  simp only [coeffH, coeffG, Bool.false_eq_true, ↓reduceIte]
  unfold factorH weightA weightB cutN cutN0 cutM sideA bCoord cCoord eCoord
  unfold scale halfScale rhoScaled
  grind

theorem secondMargin_identity (u v w : R) :
    marginTrue (bCoord u) (cCoord v) (eCoord u v w) =
      asRing secondMarginConstant + polyTail secondMarginTerms u v w := by
  simp only [polyTail, secondMarginTerms, List.foldr_cons, List.foldr_nil, Monomial.eval,
    secondMarginConstant, asRing]
  unfold marginTrue
  unfold factorH weightA weightB cutN cutN0 cutM sideA bCoord cCoord eCoord
  unfold scale halfScale rhoScaled
  grind
end Game7.Round5.Contact

namespace Game7.Round5.Contact
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]

-- The input k is 1-h. The three rows have respective positive multipliers
-- 4*S^3, 8*S^4 and 12*S^3, with S = 10^42.
def cutLeft (c e : R) : R := 4*cutM c e*(c-e)+(c-e)^2-4*costScaled
def cutRight (b c e : R) : R :=
  4*(cutN b c e+b)*e+4*cutN b c e*b-e*(c+(c-e))-4*costScaled
def cutInitial (b c : R) : R :=
  4*(halfScale-c)*c+4*cutN0 b c*b-c^2-4*costScaled
def fThree (b c e : R) : R := e*cutLeft c e+(c-e)*cutRight b c e
def fFour (b c e : R) : R := c*scale*cutLeft c e+2*cutM c e*(c-e)*cutInitial b c
def zThree (c e : R) : R := -c*e*(c-e)
def zThirteen (c e : R) : R := 3*zThree c e-4*e*(c-e)*(scale-3*c)
def zFour (c e : R) : R := scale*c*(c-e)^2-2*cutM c e*(c-e)*c^2

def gThree (ind : Bool) (b c e : R) : R :=
  if ind then (c-e)*b^2 else e*(cutM c e)^2+(c-e)*(cutN b c e)^2
def gFour (ind : Bool) (b c e : R) : R :=
  if ind then 2*cutM c e*(c-e)*b^2
  else scale*c*(cutM c e)^2+2*cutM c e*(c-e)*(cutN0 b c)^2

def scaled3 (ind : Bool) (b c e g k z : R) : R :=
  fThree b c e+4*gThree ind b c e*g-4*(c-e)*cutN b c e*b*k+zThree c e*(4*z-1)
def scaled4 (ind : Bool) (b c e g k z : R) : R :=
  fFour b c e+4*gFour ind b c e*g-8*cutM c e*(c-e)*cutN0 b c*b*k+zFour c e*(4*z-1)
def scaled13 (ind : Bool) (b c e g k z : R) : R :=
  3*fThree b c e+12*gThree ind b c e*g-12*(c-e)*cutN b c e*b*k+zThirteen c e*(4*z-1)

def corner (b c e : R) : R :=
  3*(scale+rhoScaled)*zFour c e*fThree b c e -
    (3*scale*zThree c e+rhoScaled*zThirteen c e)*fFour b c e

def combination (ind : Bool) (b c e g k z : R) : R :=
  zFour c e * (3*scale*scaled3 ind b c e g k z+rhoScaled*scaled13 ind b c e g k z) -
    (3*scale*zThree c e+rhoScaled*zThirteen c e)*scaled4 ind b c e g k z

def pSide (ind : Bool) (b c : R) : R := if ind then sideA b c else b
def rSide (ind : Bool) (b c : R) : R := if ind then b else sideA b c
def thetaOne (ind : Bool) (b c g k : R) : R :=
  let p := pSide ind b c
  let r := rSide ind b c
  4*r^2*g^2-4*p*r*g*k+p*(scale-c)*k^2+4*p*r*g-p*(scale-c)*k

theorem theta_square (ind : Bool) (b c g k : R) :
    thetaOne ind b c g k =
    (2*rSide ind b c*g-pSide ind b c*k)^2 + pSide ind b c*rSide ind b c*k^2 +
      pSide ind b c*(4*rSide ind b c*g-(scale-c)*k) := by
  cases ind <;> simp [thetaOne, pSide, rSide, sideA] <;> grind

theorem eliminate (ind : Bool) (b c e g k z : R) :
    combination ind b c e g k z =
      corner b c e + 4*(c-e)*(coeffG ind b c e*g-coeffH b c e*k) := by
  cases ind <;>
    simp [combination, scaled3, scaled4, scaled13, gThree, gFour, coeffG, coeffH,
      corner, factorH, weightA, weightB, zFour, zThirteen, zThree] <;> grind

theorem corner_at (u v w : R) :
    corner (bCoord u) (cCoord v) (eCoord u v w) = contactRow u v w := by
  unfold corner fThree fFour cutLeft cutRight cutInitial zFour zThirteen zThree
  unfold cutN cutN0 cutM sideA bCoord cCoord eCoord contactRow
  unfold scale halfScale costScaled rhoScaled
  grind

theorem margin_factored (b c e : R) :
    4*b*coeffH b c e - (scale-c)*coeffG true b c e = (c-e)*b^2*marginTrue b c e := by
  simp [coeffG, coeffH, marginTrue]
  grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

structure Domain (b c e : R) : Prop where
  bpos : 0 < b
  apos : 0 < sideA b c
  cpos : 0 < c
  epos : 0 < e
  ypos : 0 < c-e
  mpos : 0 < cutM c e
  npos : 0 < cutN b c e
  qpos : 0 < cutN0 b c
  dpos : 0 < scale-c
  triangle : 0 < scale-3*c
  largeY : 0 < 3*(c-e)-2*cutM c e

theorem domain_of_box {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    Domain (bCoord u) (cCoord v) (eCoord u v w) := by
  unfold Bounded at *
  constructor <;>
    simp only [cutN, cutN0, sideA, cutM, bCoord, cCoord, eCoord, scale, halfScale] <;> grind

theorem scale_pos : 0 < (scale : R) := by
  unfold scale
  grind

theorem rho_pos : 0 < (rhoScaled : R) := by
  unfold rhoScaled
  grind

theorem core_pos {b c e : R} (h : Domain b c e) :
    0 < scale*(c-e)-2*cutM c e*c := by
  have h1 := OrderedRing.mul_pos scale_pos h.largeY
  have h2 := OrderedRing.mul_pos h.mpos h.triangle
  grind

theorem coefficient_pos {b c e : R} (h : Domain b c e) : 0 < coeffH b c e := by
  have aa : 0 < weightA c e := by
    unfold weightA
    have hs := scale_pos (R := R)
    have hp := rho_pos (R := R)
    exact OrderedRing.mul_pos (OrderedRing.mul_pos
      (OrderedRing.mul_pos (by grind) (by grind)) h.cpos) (core_pos h)
  have bb : 0 < weightB c e := by
    unfold weightB
    have front := OrderedRing.mul_pos scale_pos h.cpos
    have hc := h.cpos
    have ht := h.triangle
    have other := OrderedRing.mul_pos rho_pos
      (show 0 < 3*c+4*(scale-3*c) by grind)
    exact OrderedRing.mul_pos h.epos (by grind)
  have a := OrderedRing.mul_pos aa h.npos
  have b0 := OrderedRing.mul_pos (OrderedRing.mul_pos bb h.mpos) h.qpos
  unfold coeffH factorH
  exact OrderedRing.mul_pos (OrderedRing.mul_pos h.ypos h.bpos) (by grind)

theorem combination_pos {ind : Bool} {b c e g k z : R}
    (h : Domain b c e) (h3 : 0 < scaled3 ind b c e g k z)
    (h4 : 0 < scaled4 ind b c e g k z) (h13 : 0 < scaled13 ind b c e g k z) :
    0 < combination ind b c e g k z := by
  have z4 : 0 < zFour c e := by
    have aux := OrderedRing.mul_pos (OrderedRing.mul_pos h.cpos h.ypos) (core_pos h)
    unfold zFour
    grind
  have neg3 : zThree c e < 0 := by
    have aux := OrderedRing.mul_pos (OrderedRing.mul_pos h.cpos h.epos) h.ypos
    unfold zThree
    grind
  have neg13 : zThirteen c e < 0 := by
    have aux := OrderedRing.mul_pos (OrderedRing.mul_pos h.epos h.ypos) h.triangle
    unfold zThirteen
    grind
  have a := OrderedRing.mul_pos scale_pos h3
  have b0 := OrderedRing.mul_pos rho_pos h13
  have p := OrderedRing.mul_pos z4
    (show 0 < 3*scale*scaled3 ind b c e g k z+rhoScaled*scaled13 ind b c e g k z by grind)
  have u := OrderedRing.mul_neg_of_pos_of_neg scale_pos neg3
  have v := OrderedRing.mul_neg_of_pos_of_neg rho_pos neg13
  have q := OrderedRing.mul_neg_of_neg_of_pos
    (show 3*scale*zThree c e+rhoScaled*zThirteen c e < 0 by grind) h4
  unfold combination
  grind

theorem tangent_in_box (ind : Bool) {u v w : R}
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    let b := bCoord u
    let c := cCoord v
    let e := eCoord u v w
    0 < 4*rSide ind b c*coeffH b c e - (scale-c)*coeffG ind b c e := by
  cases ind with
  | false =>
    have hm := positive_data firstMargin_check hu hv hw
    rw [← firstMargin_identity] at hm
    exact hm
  | true =>
    have hm := positive_data secondMargin_check hu hv hw
    rw [← secondMargin_identity] at hm
    have h := domain_of_box hu hv hw
    have b2 := OrderedRing.sq_pos (Preorder.ne_of_gt h.bpos)
    have step := OrderedRing.mul_pos (OrderedRing.mul_pos h.ypos b2) hm
    rw [← margin_factored] at step
    exact step

theorem theta_tangent {ind : Bool} {b c e g k : R}
    (h : Domain b c e) (hQ : thetaOne ind b c g k ≤ 0) :
    4*rSide ind b c*g ≤ (scale-c)*k := by
  have hp : 0 < pSide ind b c := by
    cases ind
    · exact h.bpos
    · exact h.apos
  have hr : 0 < rSide ind b c := by
    cases ind
    · exact h.apos
    · exact h.bpos
  have t1 := OrderedRing.sq_nonneg (a := 2*rSide ind b c*g-pSide ind b c*k)
  have t2 := OrderedRing.mul_nonneg (Preorder.le_of_lt (OrderedRing.mul_pos hp hr))
    (OrderedRing.sq_nonneg (a := k))
  rw [theta_square] at hQ
  apply LinearOrder.le_of_not_lt
  intro bad
  have t3 := OrderedRing.mul_pos hp (OrderedAdd.sub_pos_iff.mpr bad)
  grind

theorem reduced_corner {ind : Bool} {b c e g k : R}
    (h : Domain b c e) (hg : 0 ≤ g) (hQ : thetaOne ind b c g k ≤ 0)
    (hm : 0 < 4*rSide ind b c*coeffH b c e - (scale-c)*coeffG ind b c e) :
    coeffG ind b c e*g-coeffH b c e*k ≤ 0 := by
  have t1 := OrderedRing.mul_nonneg (Preorder.le_of_lt hm) hg
  have t2 := OrderedRing.mul_le_mul_of_nonneg_left (theta_tangent h hQ)
    (Preorder.le_of_lt (coefficient_pos h))
  apply LinearOrder.le_of_not_lt
  intro bad
  have t3 := OrderedRing.mul_pos h.dpos bad
  grind

-- No graph or certificate hypothesis is folded into the definition of the
-- conclusion. The three rows are the only strict scalar premises required.
def Active (ind : Bool) (b c e g k z : R) : Prop :=
  0 ≤ g ∧ thetaOne ind b c g k ≤ 0 ∧
  0 < scaled3 ind b c e g k z ∧ 0 < scaled4 ind b c e g k z ∧
  0 < scaled13 ind b c e g k z

theorem no_active_point (ind : Bool) {u v w : R} (g k z : R)
    (hu : Bounded (2000*u) 1) (hv : Bounded (2000*v) 1) (hw : Bounded (2000*w) 6) :
    ¬ Active ind (bCoord u) (cCoord v) (eCoord u v w) g k z := by
  intro failing
  obtain ⟨hg,hQ,h3,h4,h13⟩ := failing
  have h := domain_of_box hu hv hw
  have hm := tangent_in_box ind hu hv hw
  have bound := reduced_corner h hg hQ hm
  have nonpos := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt h.ypos) bound
  have pos := combination_pos h h3 h4 h13
  rw [eliminate, corner_at] at pos
  have neg := contact_negative hu hv hw
  grind

end Game7.Round5.Contact


end

-- ==================== r5_lean_data.lean ====================
-- Generated by r5_lean_emit.py. Each tree is indexed by its exact leaf count.
-- The Boolean index controls whether the rational contact-box rule may occur.
-- This file supplies data and a tree induction theorem. The graph reduction
-- and the polynomial tests require separate mathematical proofs.
namespace Game7.Round5

structure Row where
  index : Nat
  valid : index < 20 ∧ index ≠ 11 ∧ index ≠ 12

inductive Pair where
  | raw (j : Row)
  | atZero (j : Row)
  | atThird (i : Row)
  | eliminate (i j : Row)

inductive Method where
  | box
  | tangentOne
  | ellipseOne
  | tangentHalf
  | ellipseHalf

inductive Rule where
  | single (method : Method) (first : Pair)
  | mix (method : Method) (first second : Pair) (weightCode : Int)

structure Edge where
  i : Nat
  j : Nat
  twoThirds : Bool
  valid : i < 4 ∧ j < 4 ∧ i ≠ j

inductive Tree (allowLocal : Bool) : Nat → Type where
  | terminal (rule : Rule) : Tree allowLocal 1
  | contact (enabled : allowLocal = true) : Tree allowLocal 1
  | split {n m : Nat} (edge : Edge) (left : Tree allowLocal n)
      (right : Tree allowLocal m) : Tree allowLocal (n + m)

structure Forest (allowLocal : Bool) (total : Nat) where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  root0 : Tree allowLocal n0
  root1 : Tree allowLocal n1
  root2 : Tree allowLocal n2
  root3 : Tree allowLocal n3
  size_eq : n0 + n1 + n2 + n3 = total

namespace Tree
variable {σ : Type} {b : Bool}
variable (ordinary : σ → Rule → Bool) (localTest : σ → Bool)
variable (divide : σ → Edge → σ × σ)

def check {n : Nat} : Tree b n → σ → Bool
  | .terminal r, s => ordinary s r
  | .contact _, s => localTest s
  | .split e l r, s =>
      check l (divide s e).1 && check r (divide s e).2

theorem sound (Good : σ → Prop)
    (hRule : ∀ s r, ordinary s r = true → Good s)
    (hLocal : b = true → ∀ s, localTest s = true → Good s)
    (hSplit : ∀ s e, Good (divide s e).1 → Good (divide s e).2 → Good s)
    {n : Nat} (t : Tree b n) :
    ∀ s, check ordinary localTest divide t s = true → Good s := by
  induction t with
  | terminal r =>
      intro s h
      exact hRule s r h
  | contact enabled =>
      intro s h
      exact hLocal enabled s h
  | split e l r leftIH rightIH =>
      intro s h
      simp only [check, Bool.and_eq_true] at h
      exact hSplit s e (leftIH _ h.1) (rightIH _ h.2)
end Tree

-- A rational input is stored as its numerator and positive denominator.
structure Ratio where
  num : Nat
  den : Nat
  pos : den > 0

-- r5_compact_tree.json SHA-256 79edb750e90edc47d6a192ba45ea9021be24a99158b34c84ac20358be59b5eef
-- r5_compact_direct.json SHA-256 ef43834e1d03bb326f2429f1db269f161361c8999a2e9036c817b957f67e97a6
-- r5_small_tree.json SHA-256 684f5deb8871b4136153b1c2a1f4dbf77457132e886c76d54a559ef012ba1f11
-- r5_small_direct.json SHA-256 134ad3894242a829b925cb89d317251bbfe6d5c4efbbf254327a80cc939e1eba
def compactBound : Ratio := ⟨67098629737746009803239156131623043189237364878660144933366052327035560033, 1000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩
def compactExteriorCost : Ratio := ⟨3354931486887, 50000000000000, by decide⟩
def boxB : Ratio := ⟨3949, 20000, by decide⟩
def referenceB : Ratio := ⟨19745114251324372334546581536964561089807, 100000000000000000000000000000000000000000, by decide⟩
def radiusB : Ratio := ⟨1, 2000, by decide⟩
def boxC : Ratio := ⟨2773, 10000, by decide⟩
def referenceC : Ratio := ⟨277298619953544423880886836360507026641929, 1000000000000000000000000000000000000000000, by decide⟩
def radiusC : Ratio := ⟨1, 2000, by decide⟩
def boxE : Ratio := ⟨109, 2500, by decide⟩
def referenceE : Ratio := ⟨43599284052849735253003508996913001108163, 1000000000000000000000000000000000000000000, by decide⟩
def radiusE : Ratio := ⟨3, 1000, by decide⟩
def referenceRho : Ratio := ⟨166223342299441369493095429807700415920327, 250000000000000000000000000000000000000000, by decide⟩
def boxWidth : Ratio := ⟨1, 512, by decide⟩
def quadraticGap : Ratio := ⟨1, 200, by decide⟩
def directBound : Ratio := ⟨6709863, 100000000, by decide⟩
def reducedBound : Ratio := ⟨67098629737746009803239156131623043189237364878660144933366052327035560033, 1000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩
def reducedExteriorCost : Ratio := ⟨3354931486887, 50000000000000, by decide⟩
def reducedDirectBound : Ratio := ⟨6709863, 100000000, by decide⟩

def row0 : Row := ⟨0, by decide⟩
def row1 : Row := ⟨1, by decide⟩
def row2 : Row := ⟨2, by decide⟩
def row3 : Row := ⟨3, by decide⟩
def row4 : Row := ⟨4, by decide⟩
def row5 : Row := ⟨5, by decide⟩
def row6 : Row := ⟨6, by decide⟩
def row7 : Row := ⟨7, by decide⟩
def row8 : Row := ⟨8, by decide⟩
def row9 : Row := ⟨9, by decide⟩
def row10 : Row := ⟨10, by decide⟩
def row13 : Row := ⟨13, by decide⟩
def row14 : Row := ⟨14, by decide⟩
def row15 : Row := ⟨15, by decide⟩
def row16 : Row := ⟨16, by decide⟩
def row17 : Row := ⟨17, by decide⟩
def row18 : Row := ⟨18, by decide⟩
def row19 : Row := ⟨19, by decide⟩

def edge1 : Edge := ⟨0, 1, false, by decide⟩
def edge2 : Edge := ⟨0, 2, false, by decide⟩
def edge3 : Edge := ⟨0, 3, false, by decide⟩
def edge4 : Edge := ⟨1, 0, false, by decide⟩
def edge6 : Edge := ⟨1, 2, false, by decide⟩
def edge7 : Edge := ⟨1, 3, false, by decide⟩
def edge8 : Edge := ⟨2, 0, false, by decide⟩
def edge9 : Edge := ⟨2, 1, false, by decide⟩
def edge11 : Edge := ⟨2, 3, false, by decide⟩
def edge12 : Edge := ⟨3, 0, false, by decide⟩
def edge13 : Edge := ⟨3, 1, false, by decide⟩
def edge14 : Edge := ⟨3, 2, false, by decide⟩
def edge17 : Edge := ⟨0, 1, true, by decide⟩
def edge18 : Edge := ⟨0, 2, true, by decide⟩
def edge19 : Edge := ⟨0, 3, true, by decide⟩
def edge20 : Edge := ⟨1, 0, true, by decide⟩
def edge22 : Edge := ⟨1, 2, true, by decide⟩
def edge23 : Edge := ⟨1, 3, true, by decide⟩
def edge24 : Edge := ⟨2, 0, true, by decide⟩
def edge25 : Edge := ⟨2, 1, true, by decide⟩
def edge27 : Edge := ⟨2, 3, true, by decide⟩
def edge28 : Edge := ⟨3, 0, true, by decide⟩
def edge29 : Edge := ⟨3, 1, true, by decide⟩
def edge30 : Edge := ⟨3, 2, true, by decide⟩

def pair0 : Pair := .raw row0
def pair1 : Pair := .raw row1
def leaf0 {b : Bool} : Tree b 1 := .terminal (.mix .box pair0 pair1 (0))
def leaf1 {b : Bool} : Tree b 1 := .terminal (.mix .box pair0 pair1 (17))
def leaf2 {b : Bool} : Tree b 1 := .terminal (.mix .box pair0 pair1 (20))
def pair2 : Pair := .raw row4
def leaf3 {b : Bool} : Tree b 1 := .terminal (.mix .box pair0 pair2 (56))
def pair3 : Pair := .raw row7
def leaf4 {b : Bool} : Tree b 1 := .terminal (.mix .box pair0 pair3 (113))
def pair4 : Pair := .raw row2
def leaf5 {b : Bool} : Tree b 1 := .terminal (.mix .box pair4 pair2 (79))
def leaf6 {b : Bool} : Tree b 1 := .terminal (.mix .box pair4 pair2 (82))
def leaf7 {b : Bool} : Tree b 1 := .terminal (.single .box pair2)
def leaf8 {b : Bool} : Tree b 1 := .terminal (.mix .box pair2 pair3 (0))
def leaf9 {b : Bool} : Tree b 1 := .terminal (.mix .box pair2 pair3 (2))
def pair5 : Pair := .eliminate row1 row10
def leaf10 {b : Bool} : Tree b 1 := .terminal (.mix .box pair2 pair5 (-32))
def leaf11 {b : Bool} : Tree b 1 := .terminal (.single .box pair3)
def pair6 : Pair := .atZero row0
def pair7 : Pair := .atThird row1
def leaf12 {b : Bool} : Tree b 1 := .terminal (.mix .box pair6 pair7 (56))
def pair8 : Pair := .atZero row14
def leaf13 {b : Bool} : Tree b 1 := .terminal (.mix .box pair8 pair7 (-11))
def leaf14 {b : Bool} : Tree b 1 := .terminal (.single .box pair7)
def leaf15 {b : Bool} : Tree b 1 := .terminal (.single .box pair5)
def pair9 : Pair := .eliminate row2 row3
def leaf16 {b : Bool} : Tree b 1 := .terminal (.single .box pair9)
def pair10 : Pair := .atThird row4
def leaf17 {b : Bool} : Tree b 1 := .terminal (.single .box pair10)
def pair11 : Pair := .eliminate row4 row0
def leaf18 {b : Bool} : Tree b 1 := .terminal (.single .box pair11)
def pair12 : Pair := .eliminate row6 row3
def leaf19 {b : Bool} : Tree b 1 := .terminal (.single .box pair12)
def pair13 : Pair := .eliminate row8 row4
def leaf20 {b : Bool} : Tree b 1 := .terminal (.single .box pair13)
def leaf21 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair0 pair2 (74))
def pair14 : Pair := .raw row3
def leaf22 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair1 pair14 (60))
def leaf23 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair1 pair14 (63))
def pair15 : Pair := .raw row10
def leaf24 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair1 pair15 (-39))
def leaf25 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair1 pair15 (-38))
def leaf26 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (-8))
def leaf27 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (-7))
def leaf28 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (-6))
def leaf29 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (-4))
def leaf30 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (-1))
def leaf31 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (0))
def leaf32 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (3))
def leaf33 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (4))
def leaf34 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (6))
def leaf35 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair2 (20))
def leaf36 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair14 pair3 (10))
def leaf37 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair2 pair14 (-8))
def leaf38 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair2 pair14 (-5))
def leaf39 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair2 pair14 (5))
def pair16 : Pair := .raw row5
def leaf40 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair2 pair16 (26))
def pair17 : Pair := .atZero row3
def leaf41 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair17)
def pair18 : Pair := .eliminate row4 row3
def leaf42 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair17 pair18 (189))
def pair19 : Pair := .eliminate row14 row13
def leaf43 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair17 pair19 (248))
def pair20 : Pair := .atZero row5
def leaf44 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair20 pair10 (-13))
def pair21 : Pair := .eliminate row1 row0
def pair22 : Pair := .eliminate row6 row5
def leaf45 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair21 pair22 (188))
def pair23 : Pair := .eliminate row1 row3
def leaf46 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair23)
def leaf47 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair23 pair18 (139))
def pair24 : Pair := .eliminate row1 row5
def leaf48 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair24)
def leaf49 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair9 pair18 (104))
def leaf50 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair9 pair18 (133))
def leaf51 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair9 pair18 (137))
def leaf52 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair18)
def pair25 : Pair := .eliminate row4 row5
def leaf53 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair25 (-55))
def pair26 : Pair := .eliminate row4 row13
def leaf54 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-48))
def leaf55 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-30))
def leaf56 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-22))
def leaf57 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-17))
def leaf58 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-16))
def leaf59 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-14))
def leaf60 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-13))
def leaf61 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-12))
def leaf62 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-11))
def leaf63 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-10))
def leaf64 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-9))
def leaf65 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-7))
def leaf66 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-6))
def leaf67 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-5))
def leaf68 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-4))
def leaf69 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-3))
def leaf70 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (-2))
def leaf71 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (0))
def leaf72 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (9))
def leaf73 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (12))
def leaf74 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair26 (31))
def pair27 : Pair := .eliminate row4 row14
def leaf75 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-64))
def leaf76 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-48))
def leaf77 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-45))
def leaf78 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-39))
def leaf79 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-37))
def leaf80 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-34))
def leaf81 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-33))
def leaf82 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-32))
def leaf83 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-31))
def leaf84 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-30))
def leaf85 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-29))
def leaf86 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair27 (-27))
def leaf87 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair12 (-53))
def leaf88 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair12 (-40))
def leaf89 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair12 (-32))
def leaf90 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair22 (-48))
def pair28 : Pair := .eliminate row8 row3
def leaf91 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair28 (-32))
def leaf92 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair28 (-21))
def pair29 : Pair := .eliminate row8 row5
def leaf93 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair29 (-16))
def leaf94 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair29 (32))
def leaf95 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair18 pair19 (64))
def leaf96 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair25)
def leaf97 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair26)
def leaf98 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair26 pair18 (7))
def leaf99 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair26 pair18 (8))
def leaf100 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair26 pair18 (9))
def leaf101 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair26 pair18 (12))
def leaf102 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair26 pair12 (-50))
def leaf103 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair27 pair18 (30))
def leaf104 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair27 pair18 (33))
def leaf105 {b : Bool} : Tree b 1 := .terminal (.mix .tangentOne pair27 pair18 (34))
def leaf106 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair12)
def pair30 : Pair := .eliminate row7 row3
def leaf107 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair30)
def pair31 : Pair := .eliminate row14 row3
def leaf108 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair31)
def leaf109 {b : Bool} : Tree b 1 := .terminal (.single .tangentOne pair19)
def leaf110 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair0 pair1 (5))
def leaf111 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair0 pair4 (0))
def leaf112 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair0 pair2 (87))
def leaf113 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair0 pair2 (88))
def leaf114 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair0 pair2 (90))
def leaf115 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair0 pair2 (98))
def leaf116 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair1 pair14 (38))
def leaf117 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair1 pair14 (43))
def leaf118 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair1 pair14 (54))
def leaf119 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair4 pair14 (60))
def leaf120 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (0))
def leaf121 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (2))
def leaf122 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (4))
def leaf123 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (6))
def leaf124 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (7))
def leaf125 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (8))
def leaf126 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (10))
def leaf127 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (14))
def leaf128 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (15))
def leaf129 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (16))
def leaf130 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (17))
def leaf131 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (19))
def leaf132 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (20))
def leaf133 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (21))
def leaf134 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (22))
def leaf135 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (23))
def leaf136 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (24))
def leaf137 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (25))
def leaf138 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (28))
def leaf139 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (29))
def leaf140 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair2 (33))
def leaf141 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair3 (45))
def leaf142 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair3 (46))
def leaf143 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair3 (49))
def leaf144 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair3 (50))
def leaf145 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair3 (51))
def leaf146 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair3 (52))
def leaf147 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair3 (54))
def leaf148 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair14 pair3 (63))
def leaf149 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair14 (-24))
def leaf150 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (-12))
def leaf151 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (-9))
def leaf152 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (-8))
def leaf153 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (-4))
def leaf154 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (0))
def leaf155 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (1))
def leaf156 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (2))
def leaf157 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (3))
def leaf158 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (4))
def leaf159 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (5))
def leaf160 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair16 (7))
def leaf161 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair3 (-23))
def leaf162 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair3 (8))
def pair32 : Pair := .raw row13
def leaf163 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair32 (-24))
def leaf164 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair32 (-22))
def leaf165 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair32 (-18))
def leaf166 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair23 (64))
def leaf167 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair23 (80))
def leaf168 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair12 (80))
def leaf169 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair12 (96))
def leaf170 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair12 (100))
def leaf171 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair28 (112))
def leaf172 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair2 pair28 (128))
def leaf173 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair16 pair18 (144))
def leaf174 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair17)
def leaf175 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair17 pair7 (-40))
def leaf176 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair17 pair7 (-14))
def pair33 : Pair := .eliminate row2 row0
def leaf177 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair17 pair33 (12))
def leaf178 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair17 pair18 (161))
def leaf179 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair17 pair18 (167))
def leaf180 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair17 pair18 (180))
def leaf181 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair20 pair18 (144))
def leaf182 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair7)
def leaf183 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair23)
def pair34 : Pair := .eliminate row1 row14
def leaf184 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair23 pair34 (16))
def leaf185 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair23 pair18 (96))
def leaf186 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair23 pair18 (99))
def leaf187 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair23 pair27 (48))
def pair35 : Pair := .eliminate row1 row13
def leaf188 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair35)
def leaf189 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair33)
def leaf190 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair33 pair12 (101))
def leaf191 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair9 pair18 (103))
def leaf192 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair9 pair18 (104))
def pair36 : Pair := .eliminate row2 row4
def leaf193 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair36 pair28 (102))
def pair37 : Pair := .eliminate row2 row5
def leaf194 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair37 pair18 (80))
def leaf195 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair10 pair23 (72))
def leaf196 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair10 pair18 (144))
def leaf197 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair11)
def leaf198 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair18)
def leaf199 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (-48))
def leaf200 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (-16))
def leaf201 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (-12))
def leaf202 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (-11))
def leaf203 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (-3))
def leaf204 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (-2))
def leaf205 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (0))
def leaf206 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (16))
def leaf207 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (48))
def leaf208 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair26 (49))
def leaf209 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair27 (-32))
def leaf210 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair12 (-56))
def leaf211 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair12 (-40))
def leaf212 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair22 (-48))
def leaf213 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair22 (-32))
def leaf214 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair22 (-16))
def leaf215 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair30 (0))
def leaf216 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair19 (9))
def leaf217 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair18 pair19 (26))
def leaf218 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair26)
def leaf219 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair26 pair18 (8))
def leaf220 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair26 pair30 (-33))
def leaf221 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair12)
def pair38 : Pair := .eliminate row6 row4
def leaf222 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseOne pair12 pair38 (16))
def pair39 : Pair := .eliminate row7 row0
def leaf223 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair39)
def leaf224 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair31)
def leaf225 {b : Bool} : Tree b 1 := .terminal (.single .ellipseOne pair19)
def leaf226 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair14 pair2 (14))
def leaf227 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair2 pair12 (89))
def leaf228 {b : Bool} : Tree b 1 := .terminal (.single .tangentHalf pair5)
def leaf229 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair37 pair26 (51))
def leaf230 {b : Bool} : Tree b 1 := .terminal (.single .tangentHalf pair18)
def leaf231 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair25 (14))
def leaf232 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair26 (-20))
def leaf233 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair26 (5))
def leaf234 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair27 (-48))
def leaf235 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair27 (-25))
def leaf236 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair12 (-57))
def leaf237 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair12 (-47))
def leaf238 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair30 (-64))
def leaf239 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair30 (-16))
def leaf240 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair30 (-4))
def leaf241 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair30 (0))
def leaf242 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair30 (16))
def leaf243 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair28 (-24))
def leaf244 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair31 (8))
def leaf245 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair18 pair19 (-2))
def leaf246 {b : Bool} : Tree b 1 := .terminal (.single .tangentHalf pair26)
def leaf247 {b : Bool} : Tree b 1 := .terminal (.mix .tangentHalf pair26 pair31 (-15))
def leaf248 {b : Bool} : Tree b 1 := .terminal (.single .tangentHalf pair31)
def leaf249 {b : Bool} : Tree b 1 := .terminal (.single .tangentHalf pair19)
def leaf250 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair0 pair2 (90))
def leaf251 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair1 pair14 (48))
def leaf252 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair4 pair14 (55))
def leaf253 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair2 (16))
def leaf254 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair2 (17))
def leaf255 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair2 (18))
def leaf256 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair2 (19))
def leaf257 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair2 (20))
def leaf258 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair2 (24))
def leaf259 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair2 (25))
def leaf260 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair2 (31))
def pair40 : Pair := .raw row6
def leaf261 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair40 (7))
def leaf262 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair3 (38))
def leaf263 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair3 (46))
def pair41 : Pair := .raw row14
def leaf264 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair41 (16))
def pair42 : Pair := .eliminate row4 row10
def leaf265 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair14 pair42 (14))
def leaf266 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair2)
def leaf267 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair16 (0))
def leaf268 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair16 (2))
def leaf269 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair16 (4))
def leaf270 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair16 (6))
def leaf271 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair16 (13))
def leaf272 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair16 (15))
def leaf273 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair16 (35))
def pair43 : Pair := .raw row8
def leaf274 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair43 (12))
def leaf275 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair32 (-26))
def leaf276 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair5 (-32))
def leaf277 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair12 (101))
def leaf278 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair30 (112))
def leaf279 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair30 (120))
def leaf280 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair30 (128))
def leaf281 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair30 (144))
def leaf282 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair30 (160))
def leaf283 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair30 (176))
def leaf284 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair28 (128))
def leaf285 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair28 (136))
def leaf286 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair2 pair28 (144))
def leaf287 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair41 pair18 (129))
def leaf288 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair41 pair26 (152))
def leaf289 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair41 pair26 (160))
def leaf290 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair17 pair7 (-61))
def leaf291 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair17 pair7 (-56))
def leaf292 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair17 pair21 (-34))
def leaf293 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair17 pair34 (48))
def leaf294 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair17 pair42 (14))
def leaf295 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair17 pair31 (240))
def leaf296 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair23)
def pair44 : Pair := .eliminate row1 row4
def leaf297 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair23 pair44 (0))
def leaf298 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair23 pair24 (0))
def leaf299 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair23 pair12 (64))
def leaf300 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair9)
def leaf301 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair36)
def leaf302 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair10 pair18 (144))
def leaf303 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair10 pair18 (160))
def leaf304 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair10 pair26 (150))
def leaf305 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair10 pair19 (177))
def leaf306 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair11)
def leaf307 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair18)
def leaf308 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair25 (-85))
def leaf309 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair26 (-16))
def leaf310 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair27 (-64))
def leaf311 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair30 (16))
def leaf312 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair28 (-48))
def leaf313 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair28 (-32))
def leaf314 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair31 (19))
def leaf315 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair31 (24))
def leaf316 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair19 (2))
def leaf317 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair19 (5))
def leaf318 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair19 (9))
def leaf319 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair18 pair19 (21))
def leaf320 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair26)
def pair45 : Pair := .eliminate row7 row5
def leaf321 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair26 pair45 (-34))
def leaf322 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair12)
def leaf323 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair30)
def pair46 : Pair := .eliminate row7 row14
def leaf324 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair30 pair46 (-23))
def leaf325 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair28)
def leaf326 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair13)
def pair47 : Pair := .atThird row14
def leaf327 {b : Bool} : Tree b 1 := .terminal (.mix .ellipseHalf pair47 pair19 (168))
def leaf328 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair31)
def leaf329 {b : Bool} : Tree b 1 := .terminal (.single .ellipseHalf pair19)
def contactCell : Tree true 1 := .contact rfl

def cell0 {b : Bool} : Tree b 2 := .split edge2 leaf223 leaf106
def cell1 {b : Bool} : Tree b 3 := .split edge19 leaf223 cell0
def cell2 {b : Bool} : Tree b 4 := .split edge6 cell1 leaf306
def cell3 {b : Bool} : Tree b 5 := .split edge24 leaf278 cell2
def cell4 {b : Bool} : Tree b 6 := .split edge27 leaf278 cell3
def cell5 {b : Bool} : Tree b 7 := .split edge27 leaf325 cell4
def cell6 {b : Bool} : Tree b 2 := .split edge20 leaf313 leaf323
def cell7 {b : Bool} : Tree b 3 := .split edge22 leaf307 cell6
def cell8 {b : Bool} : Tree b 4 := .split edge28 cell7 leaf168
def cell9 {b : Bool} : Tree b 2 := .split edge3 leaf307 leaf52
def cell10 {b : Bool} : Tree b 2 := .split edge1 leaf91 leaf52
def cell11 {b : Bool} : Tree b 3 := .split edge19 leaf307 cell10
def cell12 {b : Bool} : Tree b 4 := .split edge29 leaf107 cell11
def cell13 {b : Bool} : Tree b 6 := .split edge6 cell9 cell12
def cell14 {b : Bool} : Tree b 7 := .split edge18 leaf312 cell13
def cell15 {b : Bool} : Tree b 8 := .split edge19 leaf168 cell14
def cell16 {b : Bool} : Tree b 9 := .split edge17 leaf171 cell15
def cell17 {b : Bool} : Tree b 10 := .split edge19 leaf171 cell16
def cell18 {b : Bool} : Tree b 2 := .split edge1 leaf107 leaf89
def cell19 {b : Bool} : Tree b 3 := .split edge23 leaf89 cell18
def cell20 {b : Bool} : Tree b 4 := .split edge22 leaf307 cell19
def cell21 {b : Bool} : Tree b 14 := .split edge11 cell17 cell20
def cell22 {b : Bool} : Tree b 18 := .split edge7 cell8 cell21
def cell23 {b : Bool} : Tree b 2 := .split edge18 leaf52 leaf303
def cell24 {b : Bool} : Tree b 3 := .split edge27 leaf307 cell23
def cell25 {b : Bool} : Tree b 4 := .split edge18 leaf52 cell24
def cell26 {b : Bool} : Tree b 5 := .split edge19 leaf90 cell25
def cell27 {b : Bool} : Tree b 6 := .split edge18 leaf90 cell26
def cell28 {b : Bool} : Tree b 7 := .split edge25 leaf307 cell27
def cell29 {b : Bool} : Tree b 8 := .split edge11 leaf307 cell28
def cell30 {b : Bool} : Tree b 2 := .split edge2 leaf52 leaf303
def cell31 {b : Bool} : Tree b 3 := .split edge24 cell30 leaf52
def cell32 {b : Bool} : Tree b 4 := .split edge17 leaf52 cell31
def cell33 {b : Bool} : Tree b 5 := .split edge27 leaf94 cell32
def cell34 {b : Bool} : Tree b 6 := .split edge25 leaf96 cell33
def cell35 {b : Bool} : Tree b 14 := .split edge7 cell29 cell34
def cell36 {b : Bool} : Tree b 15 := .split edge24 leaf168 cell35
def cell37 {b : Bool} : Tree b 16 := .split edge25 leaf171 cell36
def cell38 {b : Bool} : Tree b 17 := .split edge24 leaf171 cell37
def cell39 {b : Bool} : Tree b 18 := .split edge27 leaf171 cell38
def cell40 {b : Bool} : Tree b 2 := .split edge1 leaf52 leaf52
def cell41 {b : Bool} : Tree b 2 := .split edge2 leaf52 leaf52
def cell42 {b : Bool} : Tree b 4 := .split edge22 cell40 cell41
def cell43 {b : Bool} : Tree b 5 := .split edge20 leaf52 cell42
def cell44 {b : Bool} : Tree b 6 := .split edge25 leaf307 cell43
def cell45 {b : Bool} : Tree b 7 := .split edge23 leaf52 cell44
def cell46 {b : Bool} : Tree b 8 := .split edge22 leaf52 cell45
def cell47 {b : Bool} : Tree b 9 := .split edge23 leaf52 cell46
def cell48 {b : Bool} : Tree b 10 := .split edge22 leaf52 cell47
def cell49 {b : Bool} : Tree b 11 := .split edge24 leaf307 cell48
def cell50 {b : Bool} : Tree b 12 := .split edge27 leaf307 cell49
def cell51 {b : Bool} : Tree b 13 := .split edge25 leaf283 cell50
def cell52 {b : Bool} : Tree b 14 := .split edge24 leaf172 cell51
def cell53 {b : Bool} : Tree b 15 := .split edge27 leaf172 cell52
def cell54 {b : Bool} : Tree b 16 := .split edge25 leaf169 cell53
def cell55 {b : Bool} : Tree b 17 := .split edge24 leaf169 cell54
def cell56 {b : Bool} : Tree b 18 := .split edge27 leaf169 cell55
def cell57 {b : Bool} : Tree b 19 := .split edge24 leaf325 cell56
def cell58 {b : Bool} : Tree b 37 := .split edge1 cell39 cell57
def cell59 {b : Bool} : Tree b 38 := .split edge27 leaf326 cell58
def cell60 {b : Bool} : Tree b 39 := .split edge27 leaf325 cell59
def cell61 {b : Bool} : Tree b 2 := .split edge7 leaf173 leaf212
def cell62 {b : Bool} : Tree b 3 := .split edge27 leaf169 cell61
def cell63 {b : Bool} : Tree b 2 := .split edge6 leaf109 leaf109
def cell64 {b : Bool} : Tree b 3 := .split edge24 leaf319 cell63
def cell65 {b : Bool} : Tree b 4 := .split edge22 leaf108 cell64
def cell66 {b : Bool} : Tree b 5 := .split edge25 leaf108 cell65
def cell67 {b : Bool} : Tree b 6 := .split edge27 leaf108 cell66
def cell68 {b : Bool} : Tree b 7 := .split edge22 leaf108 cell67
def cell69 {b : Bool} : Tree b 8 := .split edge20 leaf97 cell68
def cell70 {b : Bool} : Tree b 9 := .split edge27 leaf328 cell69
def cell71 {b : Bool} : Tree b 2 := .split edge11 leaf109 leaf109
def cell72 {b : Bool} : Tree b 3 := .split edge3 cell71 leaf95
def cell73 {b : Bool} : Tree b 4 := .split edge30 leaf108 cell72
def cell74 {b : Bool} : Tree b 5 := .split edge25 leaf108 cell73
def cell75 {b : Bool} : Tree b 14 := .split edge7 cell70 cell74
def cell76 {b : Bool} : Tree b 15 := .split edge22 leaf307 cell75
def cell77 {b : Bool} : Tree b 16 := .split edge22 leaf307 cell76
def cell78 {b : Bool} : Tree b 2 := .split edge1 leaf317 leaf320
def cell79 {b : Bool} : Tree b 3 := .split edge19 leaf225 cell78
def cell80 {b : Bool} : Tree b 4 := .split edge27 leaf320 cell79
def cell81 {b : Bool} : Tree b 5 := .split edge25 leaf52 cell80
def cell82 {b : Bool} : Tree b 6 := .split edge23 leaf320 cell81
def cell83 {b : Bool} : Tree b 7 := .split edge2 cell82 leaf307
def cell84 {b : Bool} : Tree b 8 := .split edge24 leaf198 cell83
def cell85 {b : Bool} : Tree b 24 := .split edge2 cell77 cell84
def cell86 {b : Bool} : Tree b 27 := .split edge11 cell62 cell85
def cell87 {b : Bool} : Tree b 28 := .split edge24 leaf169 cell86
def cell88 {b : Bool} : Tree b 29 := .split edge6 cell87 leaf170
def cell89 {b : Bool} : Tree b 30 := .split edge27 leaf222 cell88
def cell90 {b : Bool} : Tree b 2 := .split edge27 leaf108 leaf52
def cell91 {b : Bool} : Tree b 2 := .split edge2 leaf316 leaf320
def cell92 {b : Bool} : Tree b 3 := .split edge2 cell91 leaf303
def cell93 {b : Bool} : Tree b 4 := .split edge19 leaf318 cell92
def cell94 {b : Bool} : Tree b 5 := .split edge24 leaf158 cell93
def cell95 {b : Bool} : Tree b 7 := .split edge2 cell90 cell94
def cell96 {b : Bool} : Tree b 8 := .split edge17 leaf93 cell95
def cell97 {b : Bool} : Tree b 9 := .split edge27 leaf267 cell96
def cell98 {b : Bool} : Tree b 10 := .split edge24 leaf267 cell97
def cell99 {b : Bool} : Tree b 11 := .split edge27 leaf284 cell98
def cell100 {b : Bool} : Tree b 12 := .split edge22 cell99 leaf284
def cell101 {b : Bool} : Tree b 42 := .split edge7 cell89 cell100
def cell102 {b : Bool} : Tree b 43 := .split edge24 leaf325 cell101
def cell103 {b : Bool} : Tree b 44 := .split edge27 leaf325 cell102
def cell104 {b : Bool} : Tree b 2 := .split edge27 leaf320 leaf97
def cell105 {b : Bool} : Tree b 3 := .split edge28 leaf52 cell104
def cell106 {b : Bool} : Tree b 4 := .split edge30 leaf52 cell105
def cell107 {b : Bool} : Tree b 5 := .split edge25 leaf302 cell106
def cell108 {b : Bool} : Tree b 6 := .split edge29 leaf107 cell107
def cell109 {b : Bool} : Tree b 7 := .split edge29 leaf107 cell108
def cell110 {b : Bool} : Tree b 8 := .split edge24 leaf324 cell109
def cell111 {b : Bool} : Tree b 9 := .split edge29 leaf107 cell110
def cell112 {b : Bool} : Tree b 10 := .split edge24 leaf324 cell111
def cell113 {b : Bool} : Tree b 11 := .split edge30 cell112 leaf160
def cell114 {b : Bool} : Tree b 12 := .split edge24 leaf325 cell113
def cell115 {b : Bool} : Tree b 56 := .split edge3 cell103 cell114
def cell116 {b : Bool} : Tree b 95 := .split edge19 cell60 cell115
def cell117 {b : Bool} : Tree b 113 := .split edge18 cell22 cell116
def cell118 {b : Bool} : Tree b 120 := .split edge17 cell5 cell117
def cell119 {b : Bool} : Tree b 2 := .split edge6 leaf241 leaf306
def cell120 {b : Bool} : Tree b 3 := .split edge27 leaf280 cell119
def cell121 {b : Bool} : Tree b 4 := .split edge24 leaf280 cell120
def cell122 {b : Bool} : Tree b 5 := .split edge27 leaf323 cell121
def cell123 {b : Bool} : Tree b 2 := .split edge20 leaf243 leaf280
def cell124 {b : Bool} : Tree b 3 := .split edge3 leaf7 cell123
def cell125 {b : Bool} : Tree b 4 := .split edge6 leaf227 cell124
def cell126 {b : Bool} : Tree b 5 := .split edge3 leaf4 cell125
def cell127 {b : Bool} : Tree b 2 := .split edge19 leaf240 leaf230
def cell128 {b : Bool} : Tree b 3 := .split edge29 leaf230 cell127
def cell129 {b : Bool} : Tree b 4 := .split edge17 leaf198 cell128
def cell130 {b : Bool} : Tree b 5 := .split edge17 leaf279 cell129
def cell131 {b : Bool} : Tree b 6 := .split edge22 leaf241 cell130
def cell132 {b : Bool} : Tree b 7 := .split edge22 leaf241 cell131
def cell133 {b : Bool} : Tree b 2 := .split edge11 leaf280 leaf241
def cell134 {b : Bool} : Tree b 3 := .split edge25 leaf280 cell133
def cell135 {b : Bool} : Tree b 10 := .split edge28 cell132 cell134
def cell136 {b : Bool} : Tree b 15 := .split edge7 cell126 cell135
def cell137 {b : Bool} : Tree b 2 := .split edge25 leaf242 leaf52
def cell138 {b : Bool} : Tree b 3 := .split edge24 leaf198 cell137
def cell139 {b : Bool} : Tree b 4 := .split edge25 leaf280 cell138
def cell140 {b : Bool} : Tree b 5 := .split edge27 leaf323 cell139
def cell141 {b : Bool} : Tree b 6 := .split edge25 leaf323 cell140
def cell142 {b : Bool} : Tree b 7 := .split edge2 cell141 leaf11
def cell143 {b : Bool} : Tree b 8 := .split edge27 leaf11 cell142
def cell144 {b : Bool} : Tree b 9 := .split edge27 leaf20 cell143
def cell145 {b : Bool} : Tree b 2 := .split edge2 leaf311 leaf280
def cell146 {b : Bool} : Tree b 3 := .split edge17 leaf307 cell145
def cell147 {b : Bool} : Tree b 4 := .split edge11 leaf280 cell146
def cell148 {b : Bool} : Tree b 2 := .split edge30 leaf196 leaf272
def cell149 {b : Bool} : Tree b 3 := .split edge29 leaf196 cell148
def cell150 {b : Bool} : Tree b 2 := .split edge2 leaf52 leaf239
def cell151 {b : Bool} : Tree b 5 := .split edge11 cell149 cell150
def cell152 {b : Bool} : Tree b 9 := .split edge24 cell147 cell151
def cell153 {b : Bool} : Tree b 10 := .split edge25 leaf323 cell152
def cell154 {b : Bool} : Tree b 11 := .split edge24 leaf323 cell153
def cell155 {b : Bool} : Tree b 12 := .split edge27 leaf323 cell154
def cell156 {b : Bool} : Tree b 13 := .split edge25 leaf323 cell155
def cell157 {b : Bool} : Tree b 2 := .split edge6 leaf196 leaf198
def cell158 {b : Bool} : Tree b 2 := .split edge3 leaf281 leaf215
def cell159 {b : Bool} : Tree b 4 := .split edge30 cell157 cell158
def cell160 {b : Bool} : Tree b 2 := .split edge2 leaf230 leaf230
def cell161 {b : Bool} : Tree b 3 := .split edge18 leaf230 cell160
def cell162 {b : Bool} : Tree b 4 := .split edge25 leaf198 cell161
def cell163 {b : Bool} : Tree b 3 := .split edge6 cell41 leaf230
def cell164 {b : Bool} : Tree b 4 := .split edge22 leaf52 cell163
def cell165 {b : Bool} : Tree b 5 := .split edge24 leaf230 cell164
def cell166 {b : Bool} : Tree b 9 := .split edge1 cell162 cell165
def cell167 {b : Bool} : Tree b 10 := .split edge23 leaf238 cell166
def cell168 {b : Bool} : Tree b 11 := .split edge22 leaf52 cell167
def cell169 {b : Bool} : Tree b 12 := .split edge22 leaf52 cell168
def cell170 {b : Bool} : Tree b 16 := .split edge11 cell159 cell169
def cell171 {b : Bool} : Tree b 2 := .split edge11 leaf282 leaf303
def cell172 {b : Bool} : Tree b 3 := .split edge1 cell171 leaf147
def cell173 {b : Bool} : Tree b 19 := .split edge2 cell170 cell172
def cell174 {b : Bool} : Tree b 2 := .split edge24 leaf285 leaf282
def cell175 {b : Bool} : Tree b 21 := .split edge6 cell173 cell174
def cell176 {b : Bool} : Tree b 22 := .split edge27 leaf326 cell175
def cell177 {b : Bool} : Tree b 23 := .split edge24 leaf326 cell176
def cell178 {b : Bool} : Tree b 36 := .split edge1 cell156 cell177
def cell179 {b : Bool} : Tree b 45 := .split edge7 cell144 cell178
def cell180 {b : Bool} : Tree b 46 := .split edge24 leaf325 cell179
def cell181 {b : Bool} : Tree b 47 := .split edge27 leaf325 cell180
def cell182 {b : Bool} : Tree b 2 := .split edge1 leaf282 leaf7
def cell183 {b : Bool} : Tree b 3 := .split edge23 leaf7 cell182
def cell184 {b : Bool} : Tree b 2 := .split edge7 leaf250 leaf260
def cell185 {b : Bool} : Tree b 2 := .split edge22 leaf249 leaf249
def cell186 {b : Bool} : Tree b 3 := .split edge22 leaf249 cell185
def cell187 {b : Bool} : Tree b 4 := .split edge20 leaf249 cell186
def cell188 {b : Bool} : Tree b 5 := .split edge27 leaf249 cell187
def cell189 {b : Bool} : Tree b 6 := .split edge22 leaf249 cell188
def cell190 {b : Bool} : Tree b 7 := .split edge20 leaf246 cell189
def cell191 {b : Bool} : Tree b 8 := .split edge27 leaf249 cell190
def cell192 {b : Bool} : Tree b 2 := .split edge11 leaf249 leaf249
def cell193 {b : Bool} : Tree b 3 := .split edge27 leaf249 cell192
def cell194 {b : Bool} : Tree b 4 := .split edge28 leaf249 cell193
def cell195 {b : Bool} : Tree b 5 := .split edge25 leaf329 cell194
def cell196 {b : Bool} : Tree b 13 := .split edge7 cell191 cell195
def cell197 {b : Bool} : Tree b 14 := .split edge22 leaf52 cell196
def cell198 {b : Bool} : Tree b 15 := .split edge22 leaf52 cell197
def cell199 {b : Bool} : Tree b 2 := .split edge18 leaf216 leaf218
def cell200 {b : Bool} : Tree b 3 := .split edge25 leaf289 cell199
def cell201 {b : Bool} : Tree b 4 := .split edge24 leaf198 cell200
def cell202 {b : Bool} : Tree b 5 := .split edge27 leaf198 cell201
def cell203 {b : Bool} : Tree b 6 := .split edge25 leaf307 cell202
def cell204 {b : Bool} : Tree b 7 := .split edge24 leaf307 cell203
def cell205 {b : Bool} : Tree b 8 := .split edge19 leaf327 cell204
def cell206 {b : Bool} : Tree b 23 := .split edge2 cell198 cell205
def cell207 {b : Bool} : Tree b 25 := .split edge11 cell184 cell206
def cell208 {b : Bool} : Tree b 28 := .split edge24 cell183 cell207
def cell209 {b : Bool} : Tree b 2 := .split edge30 leaf282 leaf146
def cell210 {b : Bool} : Tree b 3 := .split edge24 leaf142 cell209
def cell211 {b : Bool} : Tree b 31 := .split edge6 cell208 cell210
def cell212 {b : Bool} : Tree b 32 := .split edge24 leaf285 cell211
def cell213 {b : Bool} : Tree b 33 := .split edge27 leaf326 cell212
def cell214 {b : Bool} : Tree b 2 := .split edge24 leaf296 leaf282
def cell215 {b : Bool} : Tree b 3 := .split edge17 leaf282 cell214
def cell216 {b : Bool} : Tree b 2 := .split edge7 leaf217 leaf52
def cell217 {b : Bool} : Tree b 2 := .split edge18 leaf245 leaf218
def cell218 {b : Bool} : Tree b 3 := .split edge27 leaf289 cell217
def cell219 {b : Bool} : Tree b 4 := .split edge27 leaf320 cell218
def cell220 {b : Bool} : Tree b 6 := .split edge1 cell216 cell219
def cell221 {b : Bool} : Tree b 2 := .split edge11 leaf224 leaf248
def cell222 {b : Bool} : Tree b 3 := .split edge28 leaf248 cell221
def cell223 {b : Bool} : Tree b 4 := .split edge30 leaf52 cell222
def cell224 {b : Bool} : Tree b 5 := .split edge29 leaf52 cell223
def cell225 {b : Bool} : Tree b 6 := .split edge30 leaf52 cell224
def cell226 {b : Bool} : Tree b 12 := .split edge24 cell220 cell225
def cell227 {b : Bool} : Tree b 13 := .split edge25 leaf288 cell226
def cell228 {b : Bool} : Tree b 14 := .split edge25 leaf307 cell227
def cell229 {b : Bool} : Tree b 2 := .split edge3 leaf282 leaf286
def cell230 {b : Bool} : Tree b 3 := .split edge17 leaf282 cell229
def cell231 {b : Bool} : Tree b 4 := .split edge18 leaf311 cell230
def cell232 {b : Bool} : Tree b 18 := .split edge2 cell228 cell231
def cell233 {b : Bool} : Tree b 21 := .split edge11 cell215 cell232
def cell234 {b : Bool} : Tree b 22 := .split edge25 leaf296 cell233
def cell235 {b : Bool} : Tree b 23 := .split edge24 leaf325 cell234
def cell236 {b : Bool} : Tree b 56 := .split edge7 cell213 cell235
def cell237 {b : Bool} : Tree b 57 := .split edge27 leaf325 cell236
def cell238 {b : Bool} : Tree b 2 := .split edge29 leaf282 leaf262
def cell239 {b : Bool} : Tree b 2 := .split edge27 leaf220 leaf246
def cell240 {b : Bool} : Tree b 3 := .split edge29 leaf52 cell239
def cell241 {b : Bool} : Tree b 4 := .split edge30 leaf52 cell240
def cell242 {b : Bool} : Tree b 5 := .split edge6 cell241 leaf320
def cell243 {b : Bool} : Tree b 6 := .split edge24 leaf198 cell242
def cell244 {b : Bool} : Tree b 8 := .split edge11 cell238 cell243
def cell245 {b : Bool} : Tree b 9 := .split edge24 leaf296 cell244
def cell246 {b : Bool} : Tree b 10 := .split edge25 leaf296 cell245
def cell247 {b : Bool} : Tree b 11 := .split edge27 leaf325 cell246
def cell248 {b : Bool} : Tree b 12 := .split edge24 leaf325 cell247
def cell249 {b : Bool} : Tree b 69 := .split edge3 cell237 cell248
def cell250 {b : Bool} : Tree b 116 := .split edge19 cell181 cell249
def cell251 {b : Bool} : Tree b 131 := .split edge18 cell136 cell250
def cell252 {b : Bool} : Tree b 136 := .split edge17 cell122 cell251
def cell253 {b : Bool} : Tree b 2 := .split edge2 leaf189 leaf169
def cell254 {b : Bool} : Tree b 2 := .split edge3 leaf189 leaf169
def cell255 {b : Bool} : Tree b 3 := .split edge2 leaf189 cell254
def cell256 {b : Bool} : Tree b 2 := .split edge2 leaf189 leaf221
def cell257 {b : Bool} : Tree b 5 := .split edge30 cell255 cell256
def cell258 {b : Bool} : Tree b 7 := .split edge29 cell253 cell257
def cell259 {b : Bool} : Tree b 2 := .split edge1 leaf198 leaf198
def cell260 {b : Bool} : Tree b 3 := .split edge22 leaf154 cell259
def cell261 {b : Bool} : Tree b 4 := .split edge17 cell260 leaf154
def cell262 {b : Bool} : Tree b 5 := .split edge22 leaf154 cell261
def cell263 {b : Bool} : Tree b 6 := .split edge29 cell262 leaf154
def cell264 {b : Bool} : Tree b 7 := .split edge22 leaf183 cell263
def cell265 {b : Bool} : Tree b 2 := .split edge3 leaf221 leaf198
def cell266 {b : Bool} : Tree b 2 := .split edge17 leaf211 leaf154
def cell267 {b : Bool} : Tree b 3 := .split edge7 leaf154 cell266
def cell268 {b : Bool} : Tree b 4 := .split edge23 leaf169 cell267
def cell269 {b : Bool} : Tree b 6 := .split edge17 cell265 cell268
def cell270 {b : Bool} : Tree b 7 := .split edge6 leaf169 cell269
def cell271 {b : Bool} : Tree b 8 := .split edge20 leaf183 cell270
def cell272 {b : Bool} : Tree b 9 := .split edge22 leaf183 cell271
def cell273 {b : Bool} : Tree b 16 := .split edge30 cell264 cell272
def cell274 {b : Bool} : Tree b 2 := .split edge20 leaf75 leaf52
def cell275 {b : Bool} : Tree b 3 := .split edge22 leaf209 cell274
def cell276 {b : Bool} : Tree b 4 := .split edge24 leaf99 cell275
def cell277 {b : Bool} : Tree b 5 := .split edge23 leaf209 cell276
def cell278 {b : Bool} : Tree b 6 := .split edge20 leaf209 cell277
def cell279 {b : Bool} : Tree b 7 := .split edge19 leaf307 cell278
def cell280 {b : Bool} : Tree b 8 := .split edge17 leaf307 cell279
def cell281 {b : Bool} : Tree b 9 := .split edge23 leaf198 cell280
def cell282 {b : Bool} : Tree b 10 := .split edge20 leaf198 cell281
def cell283 {b : Bool} : Tree b 11 := .split edge6 leaf127 cell282
def cell284 {b : Bool} : Tree b 12 := .split edge20 leaf166 cell283
def cell285 {b : Bool} : Tree b 13 := .split edge17 leaf299 cell284
def cell286 {b : Bool} : Tree b 14 := .split edge19 leaf183 cell285
def cell287 {b : Bool} : Tree b 2 := .split edge1 leaf214 leaf194
def cell288 {b : Bool} : Tree b 3 := .split edge23 leaf183 cell287
def cell289 {b : Bool} : Tree b 2 := .split edge20 leaf194 leaf194
def cell290 {b : Bool} : Tree b 3 := .split edge18 leaf211 cell289
def cell291 {b : Bool} : Tree b 6 := .split edge11 cell288 cell290
def cell292 {b : Bool} : Tree b 7 := .split edge22 leaf152 cell291
def cell293 {b : Bool} : Tree b 2 := .split edge23 leaf194 leaf194
def cell294 {b : Bool} : Tree b 3 := .split edge30 leaf210 cell293
def cell295 {b : Bool} : Tree b 4 := .split edge22 leaf152 cell294
def cell296 {b : Bool} : Tree b 11 := .split edge3 cell292 cell295
def cell297 {b : Bool} : Tree b 12 := .split edge20 leaf150 cell296
def cell298 {b : Bool} : Tree b 2 := .split edge3 leaf199 leaf206
def cell299 {b : Bool} : Tree b 3 := .split edge29 leaf207 cell298
def cell300 {b : Bool} : Tree b 4 := .split edge28 leaf73 cell299
def cell301 {b : Bool} : Tree b 2 := .split edge19 leaf200 leaf52
def cell302 {b : Bool} : Tree b 3 := .split edge29 leaf52 cell301
def cell303 {b : Bool} : Tree b 2 := .split edge3 leaf209 leaf205
def cell304 {b : Bool} : Tree b 2 := .split edge6 leaf83 leaf83
def cell305 {b : Bool} : Tree b 3 := .split edge24 leaf82 cell304
def cell306 {b : Bool} : Tree b 4 := .split edge19 leaf75 cell305
def cell307 {b : Bool} : Tree b 5 := .split edge18 leaf52 cell306
def cell308 {b : Bool} : Tree b 7 := .split edge11 cell303 cell307
def cell309 : Tree true 2 := .split edge11 contactCell leaf82
def cell310 : Tree true 3 := .split edge23 leaf82 cell309
def cell311 : Tree true 4 := .split edge18 leaf105 cell310
def cell312 : Tree true 2 := .split edge1 leaf52 contactCell
def cell313 : Tree true 3 := .split edge27 leaf99 cell312
def cell314 : Tree true 4 := .split edge29 leaf82 cell313
def cell315 : Tree true 5 := .split edge29 leaf82 cell314
def cell316 : Tree true 9 := .split edge6 cell311 cell315
def cell317 : Tree true 10 := .split edge18 leaf76 cell316
def cell318 : Tree true 11 := .split edge27 leaf105 cell317
def cell319 : Tree true 12 := .split edge28 leaf86 cell318
def cell320 : Tree true 13 := .split edge24 leaf82 cell319
def cell321 : Tree true 14 := .split edge29 leaf82 cell320
def cell322 : Tree true 15 := .split edge24 leaf82 cell321
def cell323 : Tree true 16 := .split edge17 leaf52 cell322
def cell324 : Tree true 17 := .split edge18 leaf52 cell323
def cell325 : Tree true 24 := .split edge7 cell308 cell324
def cell326 : Tree true 25 := .split edge28 leaf74 cell325
def cell327 : Tree true 28 := .split edge1 cell302 cell326
def cell328 : Tree true 32 := .split edge6 cell300 cell327
def cell329 : Tree true 33 := .split edge17 leaf219 cell328
def cell330 : Tree true 34 := .split edge19 leaf198 cell329
def cell331 : Tree true 35 := .split edge18 leaf198 cell330
def cell332 : Tree true 36 := .split edge17 leaf198 cell331
def cell333 : Tree true 37 := .split edge3 leaf127 cell332
def cell334 {b : Bool} : Tree b 2 := .split edge24 leaf73 leaf309
def cell335 {b : Bool} : Tree b 3 := .split edge25 leaf52 cell334
def cell336 {b : Bool} : Tree b 4 := .split edge3 leaf88 cell335
def cell337 : Tree true 41 := .split edge7 cell333 cell336
def cell338 {b : Bool} : Tree b 2 := .split edge27 leaf167 leaf213
def cell339 {b : Bool} : Tree b 3 := .split edge28 leaf198 cell338
def cell340 {b : Bool} : Tree b 2 := .split edge7 leaf200 leaf218
def cell341 {b : Bool} : Tree b 3 := .split edge23 leaf198 cell340
def cell342 {b : Bool} : Tree b 4 := .split edge22 leaf198 cell341
def cell343 {b : Bool} : Tree b 5 := .split edge20 leaf198 cell342
def cell344 {b : Bool} : Tree b 8 := .split edge7 cell339 cell343
def cell345 {b : Bool} : Tree b 2 := .split edge11 leaf183 leaf185
def cell346 {b : Bool} : Tree b 3 := .split edge28 leaf213 cell345
def cell347 {b : Bool} : Tree b 4 := .split edge30 leaf198 cell346
def cell348 {b : Bool} : Tree b 5 := .split edge29 leaf198 cell347
def cell349 {b : Bool} : Tree b 6 := .split edge24 leaf166 cell348
def cell350 {b : Bool} : Tree b 14 := .split edge1 cell344 cell349
def cell351 : Tree true 55 := .split edge1 cell337 cell350
def cell352 : Tree true 67 := .split edge6 cell297 cell351
def cell353 : Tree true 81 := .split edge11 cell286 cell352
def cell354 {b : Bool} : Tree b 2 := .split edge6 leaf166 leaf310
def cell355 {b : Bool} : Tree b 2 := .split edge7 leaf310 leaf52
def cell356 {b : Bool} : Tree b 4 := .split edge6 cell354 cell355
def cell357 {b : Bool} : Tree b 5 := .split edge11 leaf265 cell356
def cell358 {b : Bool} : Tree b 6 := .split edge20 leaf293 cell357
def cell359 : Tree true 87 := .split edge2 cell353 cell358
def cell360 : Tree true 88 := .split edge23 leaf169 cell359
def cell361 : Tree true 89 := .split edge22 leaf169 cell360
def cell362 : Tree true 90 := .split edge20 leaf184 cell361
def cell363 : Tree true 91 := .split edge22 leaf183 cell362
def cell364 : Tree true 107 := .split edge18 cell273 cell363
def cell365 : Tree true 114 := .split edge17 cell258 cell364
def cell366 {b : Bool} : Tree b 2 := .split edge24 leaf106 leaf19
def cell367 {b : Bool} : Tree b 3 := .split edge3 leaf19 cell366
def cell368 {b : Bool} : Tree b 2 := .split edge2 leaf19 leaf106
def cell369 {b : Bool} : Tree b 5 := .split edge30 cell367 cell368
def cell370 {b : Bool} : Tree b 7 := .split edge29 cell366 cell369
def cell371 {b : Bool} : Tree b 2 := .split edge20 leaf197 leaf230
def cell372 {b : Bool} : Tree b 3 := .split edge22 leaf18 cell371
def cell373 {b : Bool} : Tree b 4 := .split edge7 leaf7 cell372
def cell374 {b : Bool} : Tree b 5 := .split edge22 leaf7 cell373
def cell375 {b : Bool} : Tree b 6 := .split edge17 cell374 leaf7
def cell376 {b : Bool} : Tree b 7 := .split edge23 leaf19 cell375
def cell377 {b : Bool} : Tree b 8 := .split edge22 leaf19 cell376
def cell378 {b : Bool} : Tree b 9 := .split edge22 leaf14 cell377
def cell379 {b : Bool} : Tree b 2 := .split edge20 leaf218 leaf52
def cell380 {b : Bool} : Tree b 3 := .split edge22 leaf7 cell379
def cell381 {b : Bool} : Tree b 4 := .split edge23 leaf7 cell380
def cell382 {b : Bool} : Tree b 5 := .split edge1 cell381 leaf7
def cell383 {b : Bool} : Tree b 6 := .split edge19 leaf106 cell382
def cell384 {b : Bool} : Tree b 7 := .split edge22 leaf19 cell383
def cell385 {b : Bool} : Tree b 8 := .split edge20 leaf14 cell384
def cell386 {b : Bool} : Tree b 9 := .split edge22 leaf14 cell385
def cell387 {b : Bool} : Tree b 18 := .split edge30 cell378 cell386
def cell388 {b : Bool} : Tree b 2 := .split edge22 leaf234 leaf52
def cell389 {b : Bool} : Tree b 3 := .split edge24 cell388 leaf230
def cell390 {b : Bool} : Tree b 4 := .split edge17 leaf230 cell389
def cell391 {b : Bool} : Tree b 5 := .split edge18 leaf46 cell390
def cell392 {b : Bool} : Tree b 6 := .split edge17 leaf46 cell391
def cell393 {b : Bool} : Tree b 7 := .split edge25 leaf52 cell392
def cell394 {b : Bool} : Tree b 2 := .split edge1 leaf320 leaf276
def cell395 {b : Bool} : Tree b 3 := .split edge22 leaf228 cell394
def cell396 {b : Bool} : Tree b 10 := .split edge1 cell393 cell395
def cell397 {b : Bool} : Tree b 11 := .split edge19 leaf46 cell396
def cell398 {b : Bool} : Tree b 12 := .split edge23 leaf228 cell397
def cell399 {b : Bool} : Tree b 13 := .split edge19 leaf16 cell398
def cell400 {b : Bool} : Tree b 2 := .split edge7 leaf113 leaf231
def cell401 {b : Bool} : Tree b 2 := .split edge3 leaf52 leaf99
def cell402 {b : Bool} : Tree b 2 := .split edge29 leaf246 leaf246
def cell403 {b : Bool} : Tree b 4 := .split edge17 cell401 cell402
def cell404 {b : Bool} : Tree b 5 := .split edge29 leaf246 cell403
def cell405 {b : Bool} : Tree b 6 := .split edge17 leaf52 cell404
def cell406 {b : Bool} : Tree b 7 := .split edge19 leaf52 cell405
def cell407 {b : Bool} : Tree b 8 := .split edge18 leaf52 cell406
def cell408 {b : Bool} : Tree b 9 := .split edge6 leaf206 cell407
def cell409 {b : Bool} : Tree b 11 := .split edge3 cell400 cell408
def cell410 {b : Bool} : Tree b 2 := .split edge7 leaf46 leaf52
def cell411 {b : Bool} : Tree b 3 := .split edge30 leaf52 cell410
def cell412 {b : Bool} : Tree b 2 := .split edge3 leaf52 leaf52
def cell413 {b : Bool} : Tree b 2 := .split edge20 leaf246 leaf234
def cell414 {b : Bool} : Tree b 3 := .split edge23 leaf246 cell413
def cell415 : Tree true 2 := .split edge11 contactCell leaf99
def cell416 : Tree true 3 := .split edge6 cell415 contactCell
def cell417 : Tree true 4 := .split edge23 leaf81 cell416
def cell418 : Tree true 5 := .split edge24 leaf82 cell417
def cell419 : Tree true 6 := .split edge17 leaf52 cell418
def cell420 : Tree true 7 := .split edge30 leaf82 cell419
def cell421 : Tree true 8 := .split edge24 leaf99 cell420
def cell422 : Tree true 9 := .split edge25 leaf99 cell421
def cell423 : Tree true 10 := .split edge23 leaf84 cell422
def cell424 : Tree true 11 := .split edge30 leaf103 cell423
def cell425 : Tree true 12 := .split edge19 leaf52 cell424
def cell426 : Tree true 13 := .split edge24 leaf79 cell425
def cell427 : Tree true 14 := .split edge17 leaf52 cell426
def cell428 : Tree true 15 := .split edge28 leaf85 cell427
def cell429 : Tree true 16 := .split edge30 leaf71 cell428
def cell430 : Tree true 17 := .split edge17 leaf52 cell429
def cell431 : Tree true 20 := .split edge11 cell414 cell430
def cell432 : Tree true 21 := .split edge28 leaf99 cell431
def cell433 : Tree true 23 := .split edge18 cell412 cell432
def cell434 : Tree true 24 := .split edge17 leaf52 cell433
def cell435 : Tree true 25 := .split edge30 leaf52 cell434
def cell436 : Tree true 26 := .split edge18 leaf52 cell435
def cell437 : Tree true 27 := .split edge19 leaf52 cell436
def cell438 : Tree true 28 := .split edge29 leaf52 cell437
def cell439 : Tree true 31 := .split edge3 cell411 cell438
def cell440 : Tree true 32 := .split edge17 leaf106 cell439
def cell441 : Tree true 33 := .split edge17 leaf106 cell440
def cell442 : Tree true 34 := .split edge29 leaf52 cell441
def cell443 : Tree true 45 := .split edge6 cell409 cell442
def cell444 {b : Bool} : Tree b 3 := .split edge23 leaf266 cell394
def cell445 : Tree true 48 := .split edge1 cell443 cell444
def cell446 : Tree true 49 := .split edge22 leaf7 cell445
def cell447 : Tree true 62 := .split edge11 cell399 cell446
def cell448 {b : Bool} : Tree b 2 := .split edge22 leaf188 leaf320
def cell449 {b : Bool} : Tree b 3 := .split edge24 leaf320 cell448
def cell450 {b : Bool} : Tree b 4 := .split edge27 leaf230 cell449
def cell451 {b : Bool} : Tree b 5 := .split edge6 cell450 leaf52
def cell452 {b : Bool} : Tree b 6 := .split edge27 leaf52 cell451
def cell453 {b : Bool} : Tree b 2 := .split edge6 leaf276 leaf218
def cell454 {b : Bool} : Tree b 3 := .split edge27 leaf187 cell453
def cell455 {b : Bool} : Tree b 9 := .split edge1 cell452 cell454
def cell456 {b : Bool} : Tree b 10 := .split edge23 leaf15 cell455
def cell457 : Tree true 72 := .split edge2 cell447 cell456
def cell458 : Tree true 73 := .split edge23 leaf10 cell457
def cell459 : Tree true 74 := .split edge22 leaf10 cell458
def cell460 : Tree true 75 := .split edge20 leaf14 cell459
def cell461 : Tree true 76 := .split edge22 leaf14 cell460
def cell462 : Tree true 94 := .split edge18 cell387 cell461
def cell463 : Tree true 101 := .split edge17 cell370 cell462
def compact : Forest true 471 :=
  ⟨120, 136, 114, 101, cell118, cell252, cell365, cell463, rfl⟩

def cell464 {b : Bool} : Tree b 2 := .split edge2 leaf99 leaf82
def cell465 {b : Bool} : Tree b 3 := .split edge30 cell464 leaf209
def cell466 {b : Bool} : Tree b 2 := .split edge18 leaf82 leaf83
def cell467 {b : Bool} : Tree b 3 := .split edge17 leaf82 cell466
def cell468 {b : Bool} : Tree b 2 := .split edge17 leaf83 leaf71
def cell469 {b : Bool} : Tree b 5 := .split edge25 cell467 cell468
def cell470 {b : Bool} : Tree b 6 := .split edge3 leaf83 cell469
def cell471 {b : Bool} : Tree b 7 := .split edge17 leaf82 cell470
def cell472 {b : Bool} : Tree b 8 := .split edge22 leaf71 cell471
def cell473 {b : Bool} : Tree b 9 := .split edge20 leaf71 cell472
def cell474 {b : Bool} : Tree b 10 := .split edge19 leaf71 cell473
def cell475 {b : Bool} : Tree b 2 := .split edge2 leaf104 leaf104
def cell476 {b : Bool} : Tree b 2 := .split edge11 leaf104 leaf80
def cell477 {b : Bool} : Tree b 4 := .split edge3 cell475 cell476
def cell478 {b : Bool} : Tree b 5 := .split edge11 leaf99 cell477
def cell479 {b : Bool} : Tree b 6 := .split edge7 cell478 leaf105
def cell480 {b : Bool} : Tree b 7 := .split edge2 leaf80 cell479
def cell481 {b : Bool} : Tree b 8 := .split edge1 cell480 leaf73
def cell482 {b : Bool} : Tree b 2 := .split edge2 leaf99 leaf99
def cell483 {b : Bool} : Tree b 10 := .split edge7 cell481 cell482
def cell484 {b : Bool} : Tree b 11 := .split edge3 leaf105 cell483
def cell485 {b : Bool} : Tree b 2 := .split edge3 leaf99 leaf99
def cell486 {b : Bool} : Tree b 13 := .split edge11 cell484 cell485
def cell487 {b : Bool} : Tree b 14 := .split edge1 cell486 leaf71
def cell488 {b : Bool} : Tree b 2 := .split edge3 leaf80 leaf99
def cell489 {b : Bool} : Tree b 3 := .split edge11 leaf99 cell488
def cell490 {b : Bool} : Tree b 4 := .split edge7 cell489 leaf99
def cell491 {b : Bool} : Tree b 18 := .split edge6 cell487 cell490
def cell492 {b : Bool} : Tree b 19 := .split edge27 leaf99 cell491
def cell493 {b : Bool} : Tree b 20 := .split edge29 leaf81 cell492
def cell494 {b : Bool} : Tree b 21 := .split edge24 leaf99 cell493
def cell495 {b : Bool} : Tree b 22 := .split edge19 leaf78 cell494
def cell496 {b : Bool} : Tree b 23 := .split edge30 leaf82 cell495
def cell497 {b : Bool} : Tree b 24 := .split edge28 leaf82 cell496
def cell498 {b : Bool} : Tree b 25 := .split edge17 leaf79 cell497
def cell499 {b : Bool} : Tree b 26 := .split edge18 leaf79 cell498
def cell500 {b : Bool} : Tree b 27 := .split edge29 leaf82 cell499
def cell501 {b : Bool} : Tree b 28 := .split edge30 leaf82 cell500
def cell502 {b : Bool} : Tree b 29 := .split edge30 leaf82 cell501
def cell503 {b : Bool} : Tree b 30 := .split edge19 cell502 leaf99
def cell504 {b : Bool} : Tree b 31 := .split edge17 leaf52 cell503
def cell505 {b : Bool} : Tree b 32 := .split edge19 leaf52 cell504
def cell506 {b : Bool} : Tree b 33 := .split edge17 leaf52 cell505
def cell507 {b : Bool} : Tree b 43 := .split edge7 cell474 cell506
def cell508 {b : Bool} : Tree b 44 := .split edge30 leaf58 cell507
def cell509 {b : Bool} : Tree b 2 := .split edge22 leaf104 leaf52
def cell510 {b : Bool} : Tree b 2 := .split edge23 leaf99 leaf59
def cell511 {b : Bool} : Tree b 4 := .split edge11 cell509 cell510
def cell512 {b : Bool} : Tree b 5 := .split edge25 leaf52 cell511
def cell513 {b : Bool} : Tree b 6 := .split edge23 leaf71 cell512
def cell514 {b : Bool} : Tree b 7 := .split edge20 leaf99 cell513
def cell515 {b : Bool} : Tree b 8 := .split edge20 leaf99 cell514
def cell516 {b : Bool} : Tree b 52 := .split edge2 cell508 cell515
def cell517 {b : Bool} : Tree b 55 := .split edge3 cell465 cell516
def cell518 {b : Bool} : Tree b 2 := .split edge3 leaf54 leaf99
def cell519 {b : Bool} : Tree b 3 := .split edge18 leaf52 cell518
def cell520 {b : Bool} : Tree b 58 := .split edge7 cell517 cell519
def cell521 {b : Bool} : Tree b 62 := .split edge6 cell300 cell520
def cell522 {b : Bool} : Tree b 63 := .split edge17 leaf219 cell521
def cell523 {b : Bool} : Tree b 64 := .split edge19 leaf198 cell522
def cell524 {b : Bool} : Tree b 65 := .split edge18 leaf198 cell523
def cell525 {b : Bool} : Tree b 66 := .split edge17 leaf198 cell524
def cell526 {b : Bool} : Tree b 67 := .split edge3 leaf127 cell525
def cell527 {b : Bool} : Tree b 71 := .split edge7 cell526 cell336
def cell528 {b : Bool} : Tree b 85 := .split edge1 cell527 cell350
def cell529 {b : Bool} : Tree b 97 := .split edge6 cell297 cell528
def cell530 {b : Bool} : Tree b 111 := .split edge11 cell286 cell529
def cell531 {b : Bool} : Tree b 117 := .split edge2 cell530 cell358
def cell532 {b : Bool} : Tree b 118 := .split edge23 leaf169 cell531
def cell533 {b : Bool} : Tree b 119 := .split edge22 leaf169 cell532
def cell534 {b : Bool} : Tree b 120 := .split edge20 leaf184 cell533
def cell535 {b : Bool} : Tree b 121 := .split edge22 leaf183 cell534
def cell536 {b : Bool} : Tree b 137 := .split edge18 cell273 cell535
def cell537 {b : Bool} : Tree b 144 := .split edge17 cell258 cell536
def cell538 {b : Bool} : Tree b 2 := .split edge6 leaf104 leaf99
def cell539 {b : Bool} : Tree b 3 := .split edge2 cell538 leaf99
def cell540 {b : Bool} : Tree b 4 := .split edge1 leaf52 cell539
def cell541 {b : Bool} : Tree b 5 := .split edge6 leaf81 cell540
def cell542 {b : Bool} : Tree b 6 := .split edge20 leaf99 cell541
def cell543 {b : Bool} : Tree b 7 := .split edge7 leaf99 cell542
def cell544 {b : Bool} : Tree b 8 := .split edge18 leaf105 cell543
def cell545 {b : Bool} : Tree b 9 := .split edge27 leaf99 cell544
def cell546 {b : Bool} : Tree b 10 := .split edge24 leaf99 cell545
def cell547 {b : Bool} : Tree b 11 := .split edge6 cell546 leaf99
def cell548 {b : Bool} : Tree b 12 := .split edge23 leaf99 cell547
def cell549 {b : Bool} : Tree b 13 := .split edge24 leaf99 cell548
def cell550 {b : Bool} : Tree b 14 := .split edge19 leaf52 cell549
def cell551 {b : Bool} : Tree b 15 := .split edge24 leaf99 cell550
def cell552 {b : Bool} : Tree b 16 := .split edge17 leaf52 cell551
def cell553 {b : Bool} : Tree b 17 := .split edge23 leaf235 cell552
def cell554 {b : Bool} : Tree b 18 := .split edge18 leaf52 cell553
def cell555 {b : Bool} : Tree b 19 := .split edge17 leaf52 cell554
def cell556 {b : Bool} : Tree b 20 := .split edge18 leaf52 cell555
def cell557 {b : Bool} : Tree b 21 := .split edge27 leaf52 cell556
def cell558 {b : Bool} : Tree b 3 := .split edge6 cell485 leaf80
def cell559 {b : Bool} : Tree b 4 := .split edge1 cell558 leaf104
def cell560 {b : Bool} : Tree b 5 := .split edge2 leaf99 cell559
def cell561 {b : Bool} : Tree b 6 := .split edge7 leaf81 cell560
def cell562 {b : Bool} : Tree b 2 := .split edge6 leaf97 leaf99
def cell563 {b : Bool} : Tree b 3 := .split edge11 leaf99 cell562
def cell564 {b : Bool} : Tree b 4 := .split edge7 cell563 leaf99
def cell565 {b : Bool} : Tree b 5 := .split edge2 cell564 leaf100
def cell566 {b : Bool} : Tree b 11 := .split edge3 cell561 cell565
def cell567 {b : Bool} : Tree b 12 := .split edge6 cell566 leaf52
def cell568 {b : Bool} : Tree b 13 := .split edge7 leaf82 cell567
def cell569 {b : Bool} : Tree b 14 := .split edge11 cell568 leaf81
def cell570 {b : Bool} : Tree b 15 := .split edge6 cell569 leaf59
def cell571 {b : Bool} : Tree b 16 := .split edge1 cell570 leaf71
def cell572 {b : Bool} : Tree b 17 := .split edge7 cell571 leaf105
def cell573 {b : Bool} : Tree b 18 := .split edge2 cell572 leaf99
def cell574 {b : Bool} : Tree b 19 := .split edge6 cell573 leaf99
def cell575 {b : Bool} : Tree b 20 := .split edge24 leaf99 cell574
def cell576 {b : Bool} : Tree b 21 := .split edge25 leaf99 cell575
def cell577 {b : Bool} : Tree b 22 := .split edge20 leaf97 cell576
def cell578 {b : Bool} : Tree b 23 := .split edge23 leaf246 cell577
def cell579 {b : Bool} : Tree b 24 := .split edge28 leaf104 cell578
def cell580 {b : Bool} : Tree b 25 := .split edge11 cell579 leaf99
def cell581 {b : Bool} : Tree b 26 := .split edge22 leaf82 cell580
def cell582 {b : Bool} : Tree b 27 := .split edge27 leaf82 cell581
def cell583 {b : Bool} : Tree b 28 := .split edge29 leaf99 cell582
def cell584 {b : Bool} : Tree b 29 := .split edge28 leaf99 cell583
def cell585 {b : Bool} : Tree b 30 := .split edge30 leaf52 cell584
def cell586 {b : Bool} : Tree b 31 := .split edge24 leaf99 cell585
def cell587 {b : Bool} : Tree b 32 := .split edge27 leaf99 cell586
def cell588 {b : Bool} : Tree b 33 := .split edge29 leaf52 cell587
def cell589 {b : Bool} : Tree b 34 := .split edge30 leaf52 cell588
def cell590 {b : Bool} : Tree b 35 := .split edge24 leaf234 cell589
def cell591 {b : Bool} : Tree b 56 := .split edge3 cell557 cell590
def cell592 {b : Bool} : Tree b 57 := .split edge17 leaf52 cell591
def cell593 {b : Bool} : Tree b 58 := .split edge30 leaf52 cell592
def cell594 {b : Bool} : Tree b 59 := .split edge18 leaf52 cell593
def cell595 {b : Bool} : Tree b 60 := .split edge19 leaf52 cell594
def cell596 {b : Bool} : Tree b 61 := .split edge29 leaf52 cell595
def cell597 {b : Bool} : Tree b 64 := .split edge3 cell411 cell596
def cell598 {b : Bool} : Tree b 65 := .split edge17 leaf106 cell597
def cell599 {b : Bool} : Tree b 66 := .split edge17 leaf106 cell598
def cell600 {b : Bool} : Tree b 67 := .split edge29 leaf52 cell599
def cell601 {b : Bool} : Tree b 78 := .split edge6 cell409 cell600
def cell602 {b : Bool} : Tree b 81 := .split edge1 cell601 cell444
def cell603 {b : Bool} : Tree b 82 := .split edge22 leaf7 cell602
def cell604 {b : Bool} : Tree b 95 := .split edge11 cell399 cell603
def cell605 {b : Bool} : Tree b 105 := .split edge2 cell604 cell456
def cell606 {b : Bool} : Tree b 106 := .split edge23 leaf10 cell605
def cell607 {b : Bool} : Tree b 107 := .split edge22 leaf10 cell606
def cell608 {b : Bool} : Tree b 108 := .split edge20 leaf14 cell607
def cell609 {b : Bool} : Tree b 109 := .split edge22 leaf14 cell608
def cell610 {b : Bool} : Tree b 127 := .split edge18 cell387 cell609
def cell611 {b : Bool} : Tree b 134 := .split edge17 cell370 cell610
def direct : Forest false 534 :=
  ⟨120, 136, 144, 134, cell118, cell252, cell537, cell611, rfl⟩

def cell612 {b : Bool} : Tree b 2 := .split edge2 leaf177 leaf106
def cell613 {b : Bool} : Tree b 3 := .split edge19 leaf111 cell612
def cell614 {b : Bool} : Tree b 4 := .split edge6 cell613 leaf306
def cell615 {b : Bool} : Tree b 5 := .split edge24 leaf161 cell614
def cell616 {b : Bool} : Tree b 6 := .split edge27 leaf162 cell615
def cell617 {b : Bool} : Tree b 7 := .split edge27 leaf301 cell616
def cell618 {b : Bool} : Tree b 3 := .split edge22 leaf123 cell6
def cell619 {b : Bool} : Tree b 4 := .split edge28 cell618 leaf190
def cell620 {b : Bool} : Tree b 2 := .split edge1 leaf50 leaf52
def cell621 {b : Bool} : Tree b 3 := .split edge19 leaf140 cell620
def cell622 {b : Bool} : Tree b 4 := .split edge29 leaf36 cell621
def cell623 {b : Bool} : Tree b 6 := .split edge6 cell9 cell622
def cell624 {b : Bool} : Tree b 7 := .split edge18 leaf312 cell623
def cell625 {b : Bool} : Tree b 8 := .split edge19 leaf154 cell624
def cell626 {b : Bool} : Tree b 9 := .split edge17 leaf151 cell625
def cell627 {b : Bool} : Tree b 10 := .split edge19 leaf151 cell626
def cell628 {b : Bool} : Tree b 2 := .split edge1 leaf107 leaf47
def cell629 {b : Bool} : Tree b 3 := .split edge23 leaf89 cell628
def cell630 {b : Bool} : Tree b 4 := .split edge22 leaf119 cell629
def cell631 {b : Bool} : Tree b 14 := .split edge11 cell627 cell630
def cell632 {b : Bool} : Tree b 18 := .split edge7 cell619 cell631
def cell633 {b : Bool} : Tree b 5 := .split edge19 leaf51 cell25
def cell634 {b : Bool} : Tree b 6 := .split edge18 leaf42 cell633
def cell635 {b : Bool} : Tree b 7 := .split edge25 leaf307 cell634
def cell636 {b : Bool} : Tree b 8 := .split edge11 leaf139 cell635
def cell637 {b : Bool} : Tree b 2 := .split edge2 leaf52 leaf35
def cell638 {b : Bool} : Tree b 3 := .split edge24 cell637 leaf52
def cell639 {b : Bool} : Tree b 4 := .split edge17 leaf52 cell638
def cell640 {b : Bool} : Tree b 5 := .split edge27 leaf35 cell639
def cell641 {b : Bool} : Tree b 6 := .split edge25 leaf44 cell640
def cell642 {b : Bool} : Tree b 14 := .split edge7 cell636 cell641
def cell643 {b : Bool} : Tree b 15 := .split edge24 leaf153 cell642
def cell644 {b : Bool} : Tree b 16 := .split edge25 leaf171 cell643
def cell645 {b : Bool} : Tree b 17 := .split edge24 leaf171 cell644
def cell646 {b : Bool} : Tree b 18 := .split edge27 leaf171 cell645
def cell647 {b : Bool} : Tree b 6 := .split edge25 leaf133 cell43
def cell648 {b : Bool} : Tree b 7 := .split edge23 leaf52 cell647
def cell649 {b : Bool} : Tree b 8 := .split edge22 leaf38 cell648
def cell650 {b : Bool} : Tree b 9 := .split edge23 leaf32 cell649
def cell651 {b : Bool} : Tree b 10 := .split edge22 leaf31 cell650
def cell652 {b : Bool} : Tree b 11 := .split edge24 leaf134 cell651
def cell653 {b : Bool} : Tree b 12 := .split edge27 leaf135 cell652
def cell654 {b : Bool} : Tree b 13 := .split edge25 leaf283 cell653
def cell655 {b : Bool} : Tree b 14 := .split edge24 leaf159 cell654
def cell656 {b : Bool} : Tree b 15 := .split edge27 leaf155 cell655
def cell657 {b : Bool} : Tree b 16 := .split edge25 leaf154 cell656
def cell658 {b : Bool} : Tree b 17 := .split edge24 leaf154 cell657
def cell659 {b : Bool} : Tree b 18 := .split edge27 leaf154 cell658
def cell660 {b : Bool} : Tree b 19 := .split edge24 leaf300 cell659
def cell661 {b : Bool} : Tree b 37 := .split edge1 cell646 cell660
def cell662 {b : Bool} : Tree b 38 := .split edge27 leaf193 cell661
def cell663 {b : Bool} : Tree b 39 := .split edge27 leaf274 cell662
def cell664 {b : Bool} : Tree b 2 := .split edge7 leaf148 leaf137
def cell665 {b : Bool} : Tree b 3 := .split edge27 leaf154 cell664
def cell666 {b : Bool} : Tree b 3 := .split edge24 leaf43 cell63
def cell667 {b : Bool} : Tree b 4 := .split edge22 leaf108 cell666
def cell668 {b : Bool} : Tree b 5 := .split edge25 leaf108 cell667
def cell669 {b : Bool} : Tree b 6 := .split edge27 leaf108 cell668
def cell670 {b : Bool} : Tree b 7 := .split edge22 leaf108 cell669
def cell671 {b : Bool} : Tree b 8 := .split edge20 leaf97 cell670
def cell672 {b : Bool} : Tree b 9 := .split edge27 leaf328 cell671
def cell673 {b : Bool} : Tree b 2 := .split edge11 leaf108 leaf109
def cell674 {b : Bool} : Tree b 3 := .split edge3 cell673 leaf95
def cell675 {b : Bool} : Tree b 4 := .split edge30 leaf108 cell674
def cell676 {b : Bool} : Tree b 5 := .split edge25 leaf108 cell675
def cell677 {b : Bool} : Tree b 14 := .split edge7 cell672 cell676
def cell678 {b : Bool} : Tree b 15 := .split edge22 leaf102 cell677
def cell679 {b : Bool} : Tree b 16 := .split edge22 leaf87 cell678
def cell680 {b : Bool} : Tree b 2 := .split edge1 leaf315 leaf320
def cell681 {b : Bool} : Tree b 3 := .split edge19 leaf225 cell680
def cell682 {b : Bool} : Tree b 4 := .split edge27 leaf320 cell681
def cell683 {b : Bool} : Tree b 5 := .split edge25 leaf52 cell682
def cell684 {b : Bool} : Tree b 6 := .split edge23 leaf320 cell683
def cell685 {b : Bool} : Tree b 7 := .split edge2 cell684 leaf164
def cell686 {b : Bool} : Tree b 8 := .split edge24 leaf131 cell685
def cell687 {b : Bool} : Tree b 24 := .split edge2 cell679 cell686
def cell688 {b : Bool} : Tree b 27 := .split edge11 cell665 cell687
def cell689 {b : Bool} : Tree b 28 := .split edge24 leaf156 cell688
def cell690 {b : Bool} : Tree b 29 := .split edge6 cell689 leaf159
def cell691 {b : Bool} : Tree b 30 := .split edge27 leaf157 cell690
def cell692 {b : Bool} : Tree b 2 := .split edge27 leaf108 leaf26
def cell693 {b : Bool} : Tree b 2 := .split edge2 leaf314 leaf72
def cell694 {b : Bool} : Tree b 3 := .split edge2 cell693 leaf163
def cell695 {b : Bool} : Tree b 4 := .split edge19 leaf295 cell694
def cell696 {b : Bool} : Tree b 5 := .split edge24 leaf158 cell695
def cell697 {b : Bool} : Tree b 7 := .split edge2 cell692 cell696
def cell698 {b : Bool} : Tree b 8 := .split edge17 leaf93 cell697
def cell699 {b : Bool} : Tree b 9 := .split edge27 leaf267 cell698
def cell700 {b : Bool} : Tree b 10 := .split edge24 leaf267 cell699
def cell701 {b : Bool} : Tree b 11 := .split edge27 leaf259 cell700
def cell702 {b : Bool} : Tree b 12 := .split edge22 cell701 leaf259
def cell703 {b : Bool} : Tree b 42 := .split edge7 cell691 cell702
def cell704 {b : Bool} : Tree b 43 := .split edge24 leaf325 cell703
def cell705 {b : Bool} : Tree b 44 := .split edge27 leaf325 cell704
def cell706 {b : Bool} : Tree b 3 := .split edge28 leaf30 cell104
def cell707 {b : Bool} : Tree b 4 := .split edge30 leaf31 cell706
def cell708 {b : Bool} : Tree b 5 := .split edge25 leaf92 cell707
def cell709 {b : Bool} : Tree b 6 := .split edge29 leaf106 cell708
def cell710 {b : Bool} : Tree b 7 := .split edge29 leaf48 cell709
def cell711 {b : Bool} : Tree b 8 := .split edge24 leaf129 cell710
def cell712 {b : Bool} : Tree b 9 := .split edge29 leaf48 cell711
def cell713 {b : Bool} : Tree b 10 := .split edge24 leaf138 cell712
def cell714 {b : Bool} : Tree b 11 := .split edge30 cell713 leaf160
def cell715 {b : Bool} : Tree b 12 := .split edge24 leaf290 cell714
def cell716 {b : Bool} : Tree b 56 := .split edge3 cell705 cell715
def cell717 {b : Bool} : Tree b 95 := .split edge19 cell663 cell716
def cell718 {b : Bool} : Tree b 113 := .split edge18 cell632 cell717
def cell719 {b : Bool} : Tree b 120 := .split edge17 cell617 cell718
def cell720 {b : Bool} : Tree b 3 := .split edge27 leaf154 cell119
def cell721 {b : Bool} : Tree b 4 := .split edge24 leaf280 cell720
def cell722 {b : Bool} : Tree b 5 := .split edge27 leaf144 cell721
def cell723 {b : Bool} : Tree b 2 := .split edge20 leaf243 leaf267
def cell724 {b : Bool} : Tree b 3 := .split edge3 leaf7 cell723
def cell725 {b : Bool} : Tree b 4 := .split edge6 leaf227 cell724
def cell726 {b : Bool} : Tree b 5 := .split edge3 leaf4 cell725
def cell727 {b : Bool} : Tree b 2 := .split edge19 leaf236 leaf230
def cell728 {b : Bool} : Tree b 3 := .split edge29 leaf46 cell727
def cell729 {b : Bool} : Tree b 4 := .split edge17 leaf136 cell728
def cell730 {b : Bool} : Tree b 5 := .split edge17 leaf279 cell729
def cell731 {b : Bool} : Tree b 6 := .split edge22 leaf241 cell730
def cell732 {b : Bool} : Tree b 7 := .split edge22 leaf241 cell731
def cell733 {b : Bool} : Tree b 2 := .split edge11 leaf269 leaf241
def cell734 {b : Bool} : Tree b 3 := .split edge25 leaf280 cell733
def cell735 {b : Bool} : Tree b 10 := .split edge28 cell732 cell734
def cell736 {b : Bool} : Tree b 15 := .split edge7 cell726 cell735
def cell737 {b : Bool} : Tree b 2 := .split edge25 leaf242 leaf32
def cell738 {b : Bool} : Tree b 3 := .split edge24 leaf135 cell737
def cell739 {b : Bool} : Tree b 4 := .split edge25 leaf268 cell738
def cell740 {b : Bool} : Tree b 5 := .split edge27 leaf8 cell739
def cell741 {b : Bool} : Tree b 6 := .split edge25 leaf9 cell740
def cell742 {b : Bool} : Tree b 7 := .split edge2 cell741 leaf6
def cell743 {b : Bool} : Tree b 8 := .split edge27 leaf5 cell742
def cell744 {b : Bool} : Tree b 9 := .split edge27 leaf5 cell743
def cell745 {b : Bool} : Tree b 2 := .split edge2 leaf271 leaf277
def cell746 {b : Bool} : Tree b 3 := .split edge17 leaf271 cell745
def cell747 {b : Bool} : Tree b 4 := .split edge11 leaf277 cell746
def cell748 {b : Bool} : Tree b 2 := .split edge30 leaf132 leaf272
def cell749 {b : Bool} : Tree b 3 := .split edge29 leaf126 cell748
def cell750 {b : Bool} : Tree b 5 := .split edge11 cell749 cell150
def cell751 {b : Bool} : Tree b 9 := .split edge24 cell747 cell750
def cell752 {b : Bool} : Tree b 10 := .split edge25 leaf261 cell751
def cell753 {b : Bool} : Tree b 11 := .split edge24 leaf322 cell752
def cell754 {b : Bool} : Tree b 12 := .split edge27 leaf273 cell753
def cell755 {b : Bool} : Tree b 13 := .split edge25 leaf252 cell754
def cell756 {b : Bool} : Tree b 2 := .split edge6 leaf196 leaf256
def cell757 {b : Bool} : Tree b 2 := .split edge3 leaf270 leaf258
def cell758 {b : Bool} : Tree b 4 := .split edge30 cell756 cell757
def cell759 {b : Bool} : Tree b 4 := .split edge25 leaf253 cell161
def cell760 {b : Bool} : Tree b 9 := .split edge1 cell759 cell165
def cell761 {b : Bool} : Tree b 10 := .split edge23 leaf53 cell760
def cell762 {b : Bool} : Tree b 11 := .split edge22 leaf52 cell761
def cell763 {b : Bool} : Tree b 12 := .split edge22 leaf37 cell762
def cell764 {b : Bool} : Tree b 16 := .split edge11 cell758 cell763
def cell765 {b : Bool} : Tree b 2 := .split edge11 leaf270 leaf260
def cell766 {b : Bool} : Tree b 3 := .split edge1 cell765 leaf147
def cell767 {b : Bool} : Tree b 19 := .split edge2 cell764 cell766
def cell768 {b : Bool} : Tree b 2 := .split edge24 leaf146 leaf282
def cell769 {b : Bool} : Tree b 21 := .split edge6 cell767 cell768
def cell770 {b : Bool} : Tree b 22 := .split edge27 leaf145 cell769
def cell771 {b : Bool} : Tree b 23 := .split edge24 leaf297 cell770
def cell772 {b : Bool} : Tree b 36 := .split edge1 cell755 cell771
def cell773 {b : Bool} : Tree b 45 := .split edge7 cell744 cell772
def cell774 {b : Bool} : Tree b 46 := .split edge24 leaf143 cell773
def cell775 {b : Bool} : Tree b 47 := .split edge27 leaf143 cell774
def cell776 {b : Bool} : Tree b 2 := .split edge22 leaf249 leaf248
def cell777 {b : Bool} : Tree b 3 := .split edge22 leaf249 cell776
def cell778 {b : Bool} : Tree b 4 := .split edge20 leaf249 cell777
def cell779 {b : Bool} : Tree b 5 := .split edge27 leaf248 cell778
def cell780 {b : Bool} : Tree b 6 := .split edge22 leaf108 cell779
def cell781 {b : Bool} : Tree b 7 := .split edge20 leaf246 cell780
def cell782 {b : Bool} : Tree b 8 := .split edge27 leaf248 cell781
def cell783 {b : Bool} : Tree b 5 := .split edge25 leaf224 cell194
def cell784 {b : Bool} : Tree b 13 := .split edge7 cell782 cell783
def cell785 {b : Bool} : Tree b 14 := .split edge22 leaf52 cell784
def cell786 {b : Bool} : Tree b 15 := .split edge22 leaf52 cell785
def cell787 {b : Bool} : Tree b 2 := .split edge18 leaf247 leaf218
def cell788 {b : Bool} : Tree b 3 := .split edge25 leaf287 cell787
def cell789 {b : Bool} : Tree b 4 := .split edge24 leaf257 cell788
def cell790 {b : Bool} : Tree b 5 := .split edge27 leaf257 cell789
def cell791 {b : Bool} : Tree b 6 := .split edge25 leaf255 cell790
def cell792 {b : Bool} : Tree b 7 := .split edge24 leaf258 cell791
def cell793 {b : Bool} : Tree b 8 := .split edge19 leaf305 cell792
def cell794 {b : Bool} : Tree b 23 := .split edge2 cell786 cell793
def cell795 {b : Bool} : Tree b 25 := .split edge11 cell184 cell794
def cell796 {b : Bool} : Tree b 28 := .split edge24 cell183 cell795
def cell797 {b : Bool} : Tree b 3 := .split edge24 leaf297 cell209
def cell798 {b : Bool} : Tree b 31 := .split edge6 cell796 cell797
def cell799 {b : Bool} : Tree b 32 := .split edge24 leaf297 cell798
def cell800 {b : Bool} : Tree b 33 := .split edge27 leaf297 cell799
def cell801 {b : Bool} : Tree b 2 := .split edge24 leaf251 leaf282
def cell802 {b : Bool} : Tree b 3 := .split edge17 leaf282 cell801
def cell803 {b : Bool} : Tree b 2 := .split edge7 leaf217 leaf27
def cell804 {b : Bool} : Tree b 2 := .split edge18 leaf244 leaf218
def cell805 {b : Bool} : Tree b 3 := .split edge27 leaf304 cell804
def cell806 {b : Bool} : Tree b 4 := .split edge27 leaf320 cell805
def cell807 {b : Bool} : Tree b 6 := .split edge1 cell803 cell806
def cell808 {b : Bool} : Tree b 2 := .split edge11 leaf264 leaf248
def cell809 {b : Bool} : Tree b 3 := .split edge28 leaf248 cell808
def cell810 {b : Bool} : Tree b 4 := .split edge30 leaf28 cell809
def cell811 {b : Bool} : Tree b 5 := .split edge29 leaf28 cell810
def cell812 {b : Bool} : Tree b 6 := .split edge30 leaf29 cell811
def cell813 {b : Bool} : Tree b 12 := .split edge24 cell807 cell812
def cell814 {b : Bool} : Tree b 13 := .split edge25 leaf321 cell813
def cell815 {b : Bool} : Tree b 14 := .split edge25 leaf275 cell814
def cell816 {b : Bool} : Tree b 2 := .split edge3 leaf282 leaf141
def cell817 {b : Bool} : Tree b 3 := .split edge17 leaf282 cell816
def cell818 {b : Bool} : Tree b 4 := .split edge18 leaf311 cell817
def cell819 {b : Bool} : Tree b 18 := .split edge2 cell815 cell818
def cell820 {b : Bool} : Tree b 21 := .split edge11 cell802 cell819
def cell821 {b : Bool} : Tree b 22 := .split edge25 leaf296 cell820
def cell822 {b : Bool} : Tree b 23 := .split edge24 leaf117 cell821
def cell823 {b : Bool} : Tree b 56 := .split edge7 cell800 cell822
def cell824 {b : Bool} : Tree b 57 := .split edge27 leaf263 cell823
def cell825 {b : Bool} : Tree b 2 := .split edge29 leaf254 leaf262
def cell826 {b : Bool} : Tree b 2 := .split edge27 leaf208 leaf246
def cell827 {b : Bool} : Tree b 3 := .split edge29 leaf41 cell826
def cell828 {b : Bool} : Tree b 4 := .split edge30 leaf41 cell827
def cell829 {b : Bool} : Tree b 5 := .split edge6 cell828 leaf320
def cell830 {b : Bool} : Tree b 6 := .split edge24 leaf254 cell829
def cell831 {b : Bool} : Tree b 8 := .split edge11 cell825 cell830
def cell832 {b : Bool} : Tree b 9 := .split edge24 leaf296 cell831
def cell833 {b : Bool} : Tree b 10 := .split edge25 leaf296 cell832
def cell834 {b : Bool} : Tree b 11 := .split edge27 leaf292 cell833
def cell835 {b : Bool} : Tree b 12 := .split edge24 leaf291 cell834
def cell836 {b : Bool} : Tree b 69 := .split edge3 cell824 cell835
def cell837 {b : Bool} : Tree b 116 := .split edge19 cell775 cell836
def cell838 {b : Bool} : Tree b 131 := .split edge18 cell736 cell837
def cell839 {b : Bool} : Tree b 136 := .split edge17 cell722 cell838
def cell840 {b : Bool} : Tree b 2 := .split edge2 leaf111 leaf169
def cell841 {b : Bool} : Tree b 2 := .split edge3 leaf111 leaf169
def cell842 {b : Bool} : Tree b 3 := .split edge2 leaf111 cell841
def cell843 {b : Bool} : Tree b 2 := .split edge2 leaf110 leaf221
def cell844 {b : Bool} : Tree b 5 := .split edge30 cell842 cell843
def cell845 {b : Bool} : Tree b 7 := .split edge29 cell840 cell844
def cell846 {b : Bool} : Tree b 2 := .split edge1 leaf124 leaf130
def cell847 {b : Bool} : Tree b 3 := .split edge22 leaf154 cell846
def cell848 {b : Bool} : Tree b 4 := .split edge17 cell847 leaf154
def cell849 {b : Bool} : Tree b 5 := .split edge22 leaf154 cell848
def cell850 {b : Bool} : Tree b 6 := .split edge29 cell849 leaf154
def cell851 {b : Bool} : Tree b 7 := .split edge22 leaf182 cell850
def cell852 {b : Bool} : Tree b 2 := .split edge3 leaf121 leaf198
def cell853 {b : Bool} : Tree b 2 := .split edge17 leaf179 leaf154
def cell854 {b : Bool} : Tree b 3 := .split edge7 leaf154 cell853
def cell855 {b : Bool} : Tree b 4 := .split edge23 leaf115 cell854
def cell856 {b : Bool} : Tree b 6 := .split edge17 cell852 cell855
def cell857 {b : Bool} : Tree b 7 := .split edge6 leaf115 cell856
def cell858 {b : Bool} : Tree b 8 := .split edge20 leaf182 cell857
def cell859 {b : Bool} : Tree b 9 := .split edge22 leaf182 cell858
def cell860 {b : Bool} : Tree b 16 := .split edge30 cell851 cell859
def cell861 {b : Bool} : Tree b 3 := .split edge22 leaf204 cell274
def cell862 {b : Bool} : Tree b 4 := .split edge24 leaf99 cell861
def cell863 {b : Bool} : Tree b 5 := .split edge23 leaf203 cell862
def cell864 {b : Bool} : Tree b 6 := .split edge20 leaf201 cell863
def cell865 {b : Bool} : Tree b 7 := .split edge19 leaf307 cell864
def cell866 {b : Bool} : Tree b 8 := .split edge17 leaf307 cell865
def cell867 {b : Bool} : Tree b 9 := .split edge23 leaf198 cell866
def cell868 {b : Bool} : Tree b 10 := .split edge20 leaf198 cell867
def cell869 {b : Bool} : Tree b 11 := .split edge6 leaf127 cell868
def cell870 {b : Bool} : Tree b 12 := .split edge20 leaf123 cell869
def cell871 {b : Bool} : Tree b 13 := .split edge17 leaf298 cell870
def cell872 {b : Bool} : Tree b 14 := .split edge19 leaf174 cell871
def cell873 {b : Bool} : Tree b 2 := .split edge1 leaf191 leaf192
def cell874 {b : Bool} : Tree b 3 := .split edge23 leaf116 cell873
def cell875 {b : Bool} : Tree b 3 := .split edge18 leaf178 cell289
def cell876 {b : Bool} : Tree b 6 := .split edge11 cell874 cell875
def cell877 {b : Bool} : Tree b 7 := .split edge22 leaf152 cell876
def cell878 {b : Bool} : Tree b 2 := .split edge23 leaf194 leaf181
def cell879 {b : Bool} : Tree b 3 := .split edge30 leaf192 cell878
def cell880 {b : Bool} : Tree b 4 := .split edge22 leaf152 cell879
def cell881 {b : Bool} : Tree b 11 := .split edge3 cell877 cell880
def cell882 {b : Bool} : Tree b 12 := .split edge20 leaf150 cell881
def cell883 {b : Bool} : Tree b 2 := .split edge3 leaf202 leaf77
def cell884 {b : Bool} : Tree b 2 := .split edge6 leaf68 leaf68
def cell885 {b : Bool} : Tree b 3 := .split edge24 leaf68 cell884
def cell886 {b : Bool} : Tree b 4 := .split edge19 leaf55 cell885
def cell887 {b : Bool} : Tree b 5 := .split edge18 leaf52 cell886
def cell888 {b : Bool} : Tree b 7 := .split edge11 cell883 cell887
def cell889 : Tree true 2 := .split edge11 contactCell leaf71
def cell890 : Tree true 3 := .split edge23 leaf66 cell889
def cell891 : Tree true 4 := .split edge18 leaf61 cell890
def cell892 : Tree true 4 := .split edge29 leaf64 cell313
def cell893 : Tree true 5 := .split edge29 leaf71 cell892
def cell894 : Tree true 9 := .split edge6 cell891 cell893
def cell895 : Tree true 10 := .split edge18 leaf56 cell894
def cell896 : Tree true 11 := .split edge27 leaf60 cell895
def cell897 : Tree true 12 := .split edge28 leaf86 cell896
def cell898 : Tree true 13 := .split edge24 leaf67 cell897
def cell899 : Tree true 14 := .split edge29 leaf71 cell898
def cell900 : Tree true 15 := .split edge24 leaf68 cell899
def cell901 : Tree true 16 := .split edge17 leaf52 cell900
def cell902 : Tree true 17 := .split edge18 leaf52 cell901
def cell903 : Tree true 24 := .split edge7 cell888 cell902
def cell904 : Tree true 25 := .split edge28 leaf74 cell903
def cell905 : Tree true 28 := .split edge1 cell302 cell904
def cell906 : Tree true 32 := .split edge6 cell300 cell905
def cell907 : Tree true 33 := .split edge17 leaf219 cell906
def cell908 : Tree true 34 := .split edge19 leaf198 cell907
def cell909 : Tree true 35 := .split edge18 leaf198 cell908
def cell910 : Tree true 36 := .split edge17 leaf126 cell909
def cell911 : Tree true 37 := .split edge3 leaf127 cell910
def cell912 {b : Bool} : Tree b 3 := .split edge25 leaf39 cell334
def cell913 {b : Bool} : Tree b 4 := .split edge3 leaf49 cell912
def cell914 : Tree true 41 := .split edge7 cell911 cell913
def cell915 {b : Bool} : Tree b 2 := .split edge27 leaf122 leaf180
def cell916 {b : Bool} : Tree b 3 := .split edge28 leaf130 cell915
def cell917 {b : Bool} : Tree b 2 := .split edge7 leaf200 leaf165
def cell918 {b : Bool} : Tree b 3 := .split edge23 leaf198 cell917
def cell919 {b : Bool} : Tree b 4 := .split edge22 leaf127 cell918
def cell920 {b : Bool} : Tree b 5 := .split edge20 leaf128 cell919
def cell921 {b : Bool} : Tree b 8 := .split edge7 cell916 cell920
def cell922 {b : Bool} : Tree b 2 := .split edge11 leaf118 leaf185
def cell923 {b : Bool} : Tree b 3 := .split edge28 leaf186 cell922
def cell924 {b : Bool} : Tree b 4 := .split edge30 leaf149 cell923
def cell925 {b : Bool} : Tree b 5 := .split edge29 leaf130 cell924
def cell926 {b : Bool} : Tree b 6 := .split edge24 leaf125 cell925
def cell927 {b : Bool} : Tree b 14 := .split edge1 cell921 cell926
def cell928 : Tree true 55 := .split edge1 cell914 cell927
def cell929 : Tree true 67 := .split edge6 cell882 cell928
def cell930 : Tree true 81 := .split edge11 cell872 cell929
def cell931 {b : Bool} : Tree b 2 := .split edge6 leaf120 leaf308
def cell932 {b : Bool} : Tree b 4 := .split edge6 cell931 cell355
def cell933 {b : Bool} : Tree b 5 := .split edge11 leaf294 cell932
def cell934 {b : Bool} : Tree b 6 := .split edge20 leaf175 cell933
def cell935 : Tree true 87 := .split edge2 cell930 cell934
def cell936 : Tree true 88 := .split edge23 leaf136 cell935
def cell937 : Tree true 89 := .split edge22 leaf136 cell936
def cell938 : Tree true 90 := .split edge20 leaf176 cell937
def cell939 : Tree true 91 := .split edge22 leaf182 cell938
def cell940 : Tree true 107 := .split edge18 cell860 cell939
def cell941 : Tree true 114 := .split edge17 cell845 cell940
def cell942 {b : Bool} : Tree b 2 := .split edge24 leaf34 leaf3
def cell943 {b : Bool} : Tree b 2 := .split edge24 leaf40 leaf3
def cell944 {b : Bool} : Tree b 3 := .split edge3 leaf0 cell943
def cell945 {b : Bool} : Tree b 2 := .split edge2 leaf0 leaf106
def cell946 {b : Bool} : Tree b 5 := .split edge30 cell944 cell945
def cell947 {b : Bool} : Tree b 7 := .split edge29 cell942 cell946
def cell948 {b : Bool} : Tree b 2 := .split edge20 leaf21 leaf33
def cell949 {b : Bool} : Tree b 3 := .split edge22 leaf17 cell948
def cell950 {b : Bool} : Tree b 4 := .split edge7 leaf7 cell949
def cell951 {b : Bool} : Tree b 5 := .split edge22 leaf7 cell950
def cell952 {b : Bool} : Tree b 6 := .split edge17 cell951 leaf7
def cell953 {b : Bool} : Tree b 7 := .split edge23 leaf2 cell952
def cell954 {b : Bool} : Tree b 8 := .split edge22 leaf2 cell953
def cell955 {b : Bool} : Tree b 9 := .split edge22 leaf14 cell954
def cell956 {b : Bool} : Tree b 2 := .split edge20 leaf229 leaf52
def cell957 {b : Bool} : Tree b 3 := .split edge22 leaf7 cell956
def cell958 {b : Bool} : Tree b 4 := .split edge23 leaf7 cell957
def cell959 {b : Bool} : Tree b 5 := .split edge1 cell958 leaf7
def cell960 {b : Bool} : Tree b 6 := .split edge19 leaf106 cell959
def cell961 {b : Bool} : Tree b 7 := .split edge22 leaf1 cell960
def cell962 {b : Bool} : Tree b 8 := .split edge20 leaf14 cell961
def cell963 {b : Bool} : Tree b 9 := .split edge22 leaf14 cell962
def cell964 {b : Bool} : Tree b 18 := .split edge30 cell955 cell963
def cell965 {b : Bool} : Tree b 2 := .split edge22 leaf232 leaf52
def cell966 {b : Bool} : Tree b 3 := .split edge24 cell965 leaf230
def cell967 {b : Bool} : Tree b 4 := .split edge17 leaf46 cell966
def cell968 {b : Bool} : Tree b 5 := .split edge18 leaf23 cell967
def cell969 {b : Bool} : Tree b 6 := .split edge17 leaf41 cell968
def cell970 {b : Bool} : Tree b 7 := .split edge25 leaf52 cell969
def cell971 {b : Bool} : Tree b 2 := .split edge1 leaf320 leaf114
def cell972 {b : Bool} : Tree b 3 := .split edge22 leaf25 cell971
def cell973 {b : Bool} : Tree b 10 := .split edge1 cell970 cell972
def cell974 {b : Bool} : Tree b 11 := .split edge19 leaf41 cell973
def cell975 {b : Bool} : Tree b 12 := .split edge23 leaf24 cell974
def cell976 {b : Bool} : Tree b 13 := .split edge19 leaf41 cell975
def cell977 {b : Bool} : Tree b 2 := .split edge7 leaf226 leaf237
def cell978 {b : Bool} : Tree b 11 := .split edge3 cell977 cell408
def cell979 {b : Bool} : Tree b 2 := .split edge7 leaf22 leaf32
def cell980 {b : Bool} : Tree b 3 := .split edge30 leaf52 cell979
def cell981 : Tree true 5 := .split edge24 leaf70 cell417
def cell982 : Tree true 6 := .split edge17 leaf52 cell981
def cell983 : Tree true 7 := .split edge30 leaf65 cell982
def cell984 : Tree true 8 := .split edge24 leaf99 cell983
def cell985 : Tree true 9 := .split edge25 leaf99 cell984
def cell986 : Tree true 10 := .split edge23 leaf84 cell985
def cell987 : Tree true 11 := .split edge30 leaf103 cell986
def cell988 : Tree true 12 := .split edge19 leaf52 cell987
def cell989 : Tree true 13 := .split edge24 leaf79 cell988
def cell990 : Tree true 14 := .split edge17 leaf52 cell989
def cell991 : Tree true 15 := .split edge28 leaf85 cell990
def cell992 : Tree true 16 := .split edge30 leaf71 cell991
def cell993 : Tree true 17 := .split edge17 leaf52 cell992
def cell994 : Tree true 20 := .split edge11 cell414 cell993
def cell995 : Tree true 21 := .split edge28 leaf99 cell994
def cell996 : Tree true 23 := .split edge18 cell412 cell995
def cell997 : Tree true 24 := .split edge17 leaf52 cell996
def cell998 : Tree true 25 := .split edge30 leaf52 cell997
def cell999 : Tree true 26 := .split edge18 leaf52 cell998
def cell1000 : Tree true 27 := .split edge19 leaf52 cell999
def cell1001 : Tree true 28 := .split edge29 leaf52 cell1000
def cell1002 : Tree true 31 := .split edge3 cell980 cell1001
def cell1003 : Tree true 32 := .split edge17 leaf32 cell1002
def cell1004 : Tree true 33 := .split edge17 leaf32 cell1003
def cell1005 : Tree true 34 := .split edge29 leaf52 cell1004
def cell1006 : Tree true 45 := .split edge6 cell978 cell1005
def cell1007 {b : Bool} : Tree b 2 := .split edge1 leaf320 leaf112
def cell1008 {b : Bool} : Tree b 3 := .split edge23 leaf266 cell1007
def cell1009 : Tree true 48 := .split edge1 cell1006 cell1008
def cell1010 : Tree true 49 := .split edge22 leaf7 cell1009
def cell1011 : Tree true 62 := .split edge11 cell976 cell1010
def cell1012 {b : Bool} : Tree b 6 := .split edge27 leaf41 cell451
def cell1013 {b : Bool} : Tree b 2 := .split edge6 leaf121 leaf195
def cell1014 {b : Bool} : Tree b 3 := .split edge27 leaf45 cell1013
def cell1015 {b : Bool} : Tree b 9 := .split edge1 cell1012 cell1014
def cell1016 {b : Bool} : Tree b 10 := .split edge23 leaf12 cell1015
def cell1017 : Tree true 72 := .split edge2 cell1011 cell1016
def cell1018 : Tree true 73 := .split edge23 leaf13 cell1017
def cell1019 : Tree true 74 := .split edge22 leaf13 cell1018
def cell1020 : Tree true 75 := .split edge20 leaf14 cell1019
def cell1021 : Tree true 76 := .split edge22 leaf14 cell1020
def cell1022 : Tree true 94 := .split edge18 cell964 cell1021
def cell1023 : Tree true 101 := .split edge17 cell947 cell1022
def reduced : Forest true 471 :=
  ⟨120, 136, 114, 101, cell719, cell839, cell941, cell1023, rfl⟩

def cell1024 {b : Bool} : Tree b 2 := .split edge2 leaf99 leaf65
def cell1025 {b : Bool} : Tree b 3 := .split edge30 cell1024 leaf202
def cell1026 {b : Bool} : Tree b 2 := .split edge18 leaf66 leaf66
def cell1027 {b : Bool} : Tree b 3 := .split edge17 leaf69 cell1026
def cell1028 {b : Bool} : Tree b 2 := .split edge17 leaf67 leaf71
def cell1029 {b : Bool} : Tree b 5 := .split edge25 cell1027 cell1028
def cell1030 {b : Bool} : Tree b 6 := .split edge3 leaf69 cell1029
def cell1031 {b : Bool} : Tree b 7 := .split edge17 leaf71 cell1030
def cell1032 {b : Bool} : Tree b 8 := .split edge22 leaf71 cell1031
def cell1033 {b : Bool} : Tree b 9 := .split edge20 leaf71 cell1032
def cell1034 {b : Bool} : Tree b 10 := .split edge19 leaf71 cell1033
def cell1035 {b : Bool} : Tree b 2 := .split edge11 leaf62 leaf62
def cell1036 {b : Bool} : Tree b 4 := .split edge3 cell475 cell1035
def cell1037 {b : Bool} : Tree b 5 := .split edge11 leaf99 cell1036
def cell1038 {b : Bool} : Tree b 6 := .split edge7 cell1037 leaf62
def cell1039 {b : Bool} : Tree b 7 := .split edge2 leaf80 cell1038
def cell1040 {b : Bool} : Tree b 8 := .split edge1 cell1039 leaf73
def cell1041 {b : Bool} : Tree b 10 := .split edge7 cell1040 cell482
def cell1042 {b : Bool} : Tree b 11 := .split edge3 leaf61 cell1041
def cell1043 {b : Bool} : Tree b 13 := .split edge11 cell1042 cell485
def cell1044 {b : Bool} : Tree b 14 := .split edge1 cell1043 leaf71
def cell1045 {b : Bool} : Tree b 2 := .split edge3 leaf62 leaf99
def cell1046 {b : Bool} : Tree b 3 := .split edge11 leaf99 cell1045
def cell1047 {b : Bool} : Tree b 4 := .split edge7 cell1046 leaf99
def cell1048 {b : Bool} : Tree b 18 := .split edge6 cell1044 cell1047
def cell1049 {b : Bool} : Tree b 19 := .split edge27 leaf99 cell1048
def cell1050 {b : Bool} : Tree b 20 := .split edge29 leaf81 cell1049
def cell1051 {b : Bool} : Tree b 21 := .split edge24 leaf99 cell1050
def cell1052 {b : Bool} : Tree b 22 := .split edge19 leaf101 cell1051
def cell1053 {b : Bool} : Tree b 23 := .split edge30 leaf65 cell1052
def cell1054 {b : Bool} : Tree b 24 := .split edge28 leaf68 cell1053
def cell1055 {b : Bool} : Tree b 25 := .split edge17 leaf79 cell1054
def cell1056 {b : Bool} : Tree b 26 := .split edge18 leaf79 cell1055
def cell1057 {b : Bool} : Tree b 27 := .split edge29 leaf67 cell1056
def cell1058 {b : Bool} : Tree b 28 := .split edge30 leaf71 cell1057
def cell1059 {b : Bool} : Tree b 29 := .split edge30 leaf71 cell1058
def cell1060 {b : Bool} : Tree b 30 := .split edge19 cell1059 leaf99
def cell1061 {b : Bool} : Tree b 31 := .split edge17 leaf52 cell1060
def cell1062 {b : Bool} : Tree b 32 := .split edge19 leaf52 cell1061
def cell1063 {b : Bool} : Tree b 33 := .split edge17 leaf52 cell1062
def cell1064 {b : Bool} : Tree b 43 := .split edge7 cell1034 cell1063
def cell1065 {b : Bool} : Tree b 44 := .split edge30 leaf58 cell1064
def cell1066 {b : Bool} : Tree b 2 := .split edge22 leaf62 leaf52
def cell1067 {b : Bool} : Tree b 4 := .split edge11 cell1066 cell510
def cell1068 {b : Bool} : Tree b 5 := .split edge25 leaf52 cell1067
def cell1069 {b : Bool} : Tree b 6 := .split edge23 leaf71 cell1068
def cell1070 {b : Bool} : Tree b 7 := .split edge20 leaf99 cell1069
def cell1071 {b : Bool} : Tree b 8 := .split edge20 leaf99 cell1070
def cell1072 {b : Bool} : Tree b 52 := .split edge2 cell1065 cell1071
def cell1073 {b : Bool} : Tree b 55 := .split edge3 cell1025 cell1072
def cell1074 {b : Bool} : Tree b 58 := .split edge7 cell1073 cell519
def cell1075 {b : Bool} : Tree b 62 := .split edge6 cell300 cell1074
def cell1076 {b : Bool} : Tree b 63 := .split edge17 leaf219 cell1075
def cell1077 {b : Bool} : Tree b 64 := .split edge19 leaf198 cell1076
def cell1078 {b : Bool} : Tree b 65 := .split edge18 leaf198 cell1077
def cell1079 {b : Bool} : Tree b 66 := .split edge17 leaf126 cell1078
def cell1080 {b : Bool} : Tree b 67 := .split edge3 leaf127 cell1079
def cell1081 {b : Bool} : Tree b 71 := .split edge7 cell1080 cell913
def cell1082 {b : Bool} : Tree b 85 := .split edge1 cell1081 cell927
def cell1083 {b : Bool} : Tree b 97 := .split edge6 cell882 cell1082
def cell1084 {b : Bool} : Tree b 111 := .split edge11 cell872 cell1083
def cell1085 {b : Bool} : Tree b 117 := .split edge2 cell1084 cell934
def cell1086 {b : Bool} : Tree b 118 := .split edge23 leaf136 cell1085
def cell1087 {b : Bool} : Tree b 119 := .split edge22 leaf136 cell1086
def cell1088 {b : Bool} : Tree b 120 := .split edge20 leaf176 cell1087
def cell1089 {b : Bool} : Tree b 121 := .split edge22 leaf182 cell1088
def cell1090 {b : Bool} : Tree b 137 := .split edge18 cell860 cell1089
def cell1091 {b : Bool} : Tree b 144 := .split edge17 cell845 cell1090
def cell1092 {b : Bool} : Tree b 8 := .split edge18 leaf61 cell543
def cell1093 {b : Bool} : Tree b 9 := .split edge27 leaf99 cell1092
def cell1094 {b : Bool} : Tree b 10 := .split edge24 leaf99 cell1093
def cell1095 {b : Bool} : Tree b 11 := .split edge6 cell1094 leaf99
def cell1096 {b : Bool} : Tree b 12 := .split edge23 leaf99 cell1095
def cell1097 {b : Bool} : Tree b 13 := .split edge24 leaf99 cell1096
def cell1098 {b : Bool} : Tree b 14 := .split edge19 leaf52 cell1097
def cell1099 {b : Bool} : Tree b 15 := .split edge24 leaf99 cell1098
def cell1100 {b : Bool} : Tree b 16 := .split edge17 leaf52 cell1099
def cell1101 {b : Bool} : Tree b 17 := .split edge23 leaf233 cell1100
def cell1102 {b : Bool} : Tree b 18 := .split edge18 leaf52 cell1101
def cell1103 {b : Bool} : Tree b 19 := .split edge17 leaf52 cell1102
def cell1104 {b : Bool} : Tree b 20 := .split edge18 leaf52 cell1103
def cell1105 {b : Bool} : Tree b 21 := .split edge27 leaf52 cell1104
def cell1106 {b : Bool} : Tree b 3 := .split edge6 cell485 leaf62
def cell1107 {b : Bool} : Tree b 4 := .split edge1 cell1106 leaf104
def cell1108 {b : Bool} : Tree b 5 := .split edge2 leaf99 cell1107
def cell1109 {b : Bool} : Tree b 6 := .split edge7 leaf63 cell1108
def cell1110 {b : Bool} : Tree b 11 := .split edge3 cell1109 cell565
def cell1111 {b : Bool} : Tree b 12 := .split edge6 cell1110 leaf52
def cell1112 {b : Bool} : Tree b 13 := .split edge7 leaf68 cell1111
def cell1113 {b : Bool} : Tree b 14 := .split edge11 cell1112 leaf63
def cell1114 {b : Bool} : Tree b 15 := .split edge6 cell1113 leaf59
def cell1115 {b : Bool} : Tree b 16 := .split edge1 cell1114 leaf71
def cell1116 {b : Bool} : Tree b 17 := .split edge7 cell1115 leaf61
def cell1117 {b : Bool} : Tree b 18 := .split edge2 cell1116 leaf99
def cell1118 {b : Bool} : Tree b 19 := .split edge6 cell1117 leaf99
def cell1119 {b : Bool} : Tree b 20 := .split edge24 leaf99 cell1118
def cell1120 {b : Bool} : Tree b 21 := .split edge25 leaf99 cell1119
def cell1121 {b : Bool} : Tree b 22 := .split edge20 leaf97 cell1120
def cell1122 {b : Bool} : Tree b 23 := .split edge23 leaf246 cell1121
def cell1123 {b : Bool} : Tree b 24 := .split edge28 leaf104 cell1122
def cell1124 {b : Bool} : Tree b 25 := .split edge11 cell1123 leaf99
def cell1125 {b : Bool} : Tree b 26 := .split edge22 leaf71 cell1124
def cell1126 {b : Bool} : Tree b 27 := .split edge27 leaf98 cell1125
def cell1127 {b : Bool} : Tree b 28 := .split edge29 leaf99 cell1126
def cell1128 {b : Bool} : Tree b 29 := .split edge28 leaf99 cell1127
def cell1129 {b : Bool} : Tree b 30 := .split edge30 leaf52 cell1128
def cell1130 {b : Bool} : Tree b 31 := .split edge24 leaf99 cell1129
def cell1131 {b : Bool} : Tree b 32 := .split edge27 leaf99 cell1130
def cell1132 {b : Bool} : Tree b 33 := .split edge29 leaf52 cell1131
def cell1133 {b : Bool} : Tree b 34 := .split edge30 leaf52 cell1132
def cell1134 {b : Bool} : Tree b 35 := .split edge24 leaf57 cell1133
def cell1135 {b : Bool} : Tree b 56 := .split edge3 cell1105 cell1134
def cell1136 {b : Bool} : Tree b 57 := .split edge17 leaf52 cell1135
def cell1137 {b : Bool} : Tree b 58 := .split edge30 leaf52 cell1136
def cell1138 {b : Bool} : Tree b 59 := .split edge18 leaf52 cell1137
def cell1139 {b : Bool} : Tree b 60 := .split edge19 leaf52 cell1138
def cell1140 {b : Bool} : Tree b 61 := .split edge29 leaf52 cell1139
def cell1141 {b : Bool} : Tree b 64 := .split edge3 cell980 cell1140
def cell1142 {b : Bool} : Tree b 65 := .split edge17 leaf32 cell1141
def cell1143 {b : Bool} : Tree b 66 := .split edge17 leaf32 cell1142
def cell1144 {b : Bool} : Tree b 67 := .split edge29 leaf52 cell1143
def cell1145 {b : Bool} : Tree b 78 := .split edge6 cell978 cell1144
def cell1146 {b : Bool} : Tree b 81 := .split edge1 cell1145 cell1008
def cell1147 {b : Bool} : Tree b 82 := .split edge22 leaf7 cell1146
def cell1148 {b : Bool} : Tree b 95 := .split edge11 cell976 cell1147
def cell1149 {b : Bool} : Tree b 105 := .split edge2 cell1148 cell1016
def cell1150 {b : Bool} : Tree b 106 := .split edge23 leaf13 cell1149
def cell1151 {b : Bool} : Tree b 107 := .split edge22 leaf13 cell1150
def cell1152 {b : Bool} : Tree b 108 := .split edge20 leaf14 cell1151
def cell1153 {b : Bool} : Tree b 109 := .split edge22 leaf14 cell1152
def cell1154 {b : Bool} : Tree b 127 := .split edge18 cell964 cell1153
def cell1155 {b : Bool} : Tree b 134 := .split edge17 cell947 cell1154
def reducedDirect : Forest false 534 :=
  ⟨120, 136, 144, 134, cell719, cell839, cell1091, cell1155, rfl⟩

end Game7.Round5

-- ==================== Poly4Sound.lean ====================

/-!
# Soundness of the Game 7 tetrahedral certificate checker

The executable checks use integer coefficients throughout. For proofs, each
covered state supplies one family of barycentric weights. Polynomial evaluation
at those weights connects the sign tests to the scalar inequalities.

Ordinary leaves use the lower exterior threshold. Contact leaves use the
certified threshold itself and are restricted to the large regime.
-/

namespace Game7.Round5

open FinalClosure

/-! ## Sparse integer polynomials -/

/-- A four-variable monomial, stored by its four natural exponents. -/
structure Mono where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  deriving DecidableEq, Repr

abbrev Poly4 := List (Mono × Int)

namespace Mono

def add (a b : Mono) : Mono :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3⟩

def basis (i : Fin 4) : Mono :=
  ⟨if i.val = 0 then 1 else 0,
   if i.val = 1 then 1 else 0,
   if i.val = 2 then 1 else 0,
   if i.val = 3 then 1 else 0⟩

def eval (m : Mono) (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ m.e0 * x 1 ^ m.e1 * x 2 ^ m.e2 * x 3 ^ m.e3

/-- Lexicographic comparison. Adding a fixed exponent vector preserves this order. -/
def lt (a b : Mono) : Bool :=
  if a.e0 != b.e0 then a.e0 < b.e0
  else if a.e1 != b.e1 then a.e1 < b.e1
  else if a.e2 != b.e2 then a.e2 < b.e2
  else a.e3 < b.e3

end Mono

def termEval (t : Mono × Int) (x : Fin 4 → ℝ) : ℝ :=
  (t.2 : ℝ) * Mono.eval t.1 x

def evalPoly4 : Poly4 → (Fin 4 → ℝ) → ℝ
  | [], _ => 0
  | t :: p, x => termEval t x + evalPoly4 p x

/-- Emit a term only when it survives cancellation. -/
private def emitTerm (t : Mono × Int) (p : Poly4) : Poly4 :=
  if t.2 = 0 then p else t :: p

/-- Insert into a sorted list. The continuation processes the suffix only, so
adding two sorted polynomials traverses each input once. -/
private def insertWith (t : Mono × Int) (rest : Poly4 → Poly4) : Poly4 → Poly4
  | [] => emitTerm t (rest [])
  | b :: q =>
    if t.1.lt b.1 then emitTerm t (rest (b :: q))
    else if t.1 = b.1 then emitTerm (t.1, t.2 + b.2) (rest q)
    else b :: insertWith t rest q

def insertTerm (t : Mono × Int) (p : Poly4) : Poly4 :=
  insertWith t (fun q => q) p

def normalize (p : Poly4) : Poly4 := p.foldr insertTerm []

private def mergeTerms : Poly4 → Poly4 → Poly4
  | [] => fun q => q
  | t :: p => insertWith t (mergeTerms p)

def addNorm (p q : Poly4) : Poly4 := mergeTerms (normalize p) (normalize q)
def add := addNorm
def neg : Poly4 → Poly4
  | [] => []
  | (m, c) :: p => (m, -c) :: neg p
def subNorm (p q : Poly4) : Poly4 := addNorm p (neg q)
def sub := subNorm
def scaleInt (k : Int) : Poly4 → Poly4
  | [] => []
  | (m, c) :: p => emitTerm (m, k * c) (scaleInt k p)

private def timesTerm (a : Mono × Int) (q : Poly4) : Poly4 :=
  q.map (fun b => (Mono.add a.1 b.1, a.2 * b.2))

/-- Each bucket is empty or a sum of 2^i partial products. This avoids
repeatedly traversing the full accumulated polynomial during multiplication. -/
private def carryProduct (p : Poly4) : List Poly4 → List Poly4
  | [] => [p]
  | [] :: qs => p :: qs
  | (b :: q) :: qs => [] :: carryProduct (mergeTerms p (b :: q)) qs

private def products (p q : Poly4) : List Poly4 :=
  p.foldr (fun a qs => carryProduct (timesTerm a q) qs) []

def mulNorm (p q : Poly4) : Poly4 :=
  (products (normalize p) (normalize q)).foldr mergeTerms []

def mul := mulNorm

private def divideTerms : Poly4 → Int → Poly4
  | [], _ => []
  | (m, c) :: p, k => (m, c / k) :: divideTerms p k

def divExact (p : Poly4) (k : Int) : Poly4 := normalize (divideTerms p k)

def polyGcd : Poly4 → Nat
  | [] => 0
  | t :: p => Nat.gcd t.2.natAbs (polyGcd p)

def primitiveScale (p : Poly4) : Nat := max 1 (polyGcd p)

def primitive (p : Poly4) : Poly4 := divExact p (primitiveScale p)

def allNonneg (p : Poly4) : Bool :=
  p.all (fun t => decide (0 ≤ t.2))
def isZero (p : Poly4) : Bool := p.all (fun t => t.2 == 0)
def targetMono (deg : Nat) (var : Fin 4) : Mono :=
  ⟨if var.val = 0 then deg else 0, if var.val = 1 then deg else 0,
   if var.val = 2 then deg else 0, if var.val = 3 then deg else 0⟩
def purePos (p : Poly4) (deg : Nat) (var : Fin 4) : Bool :=
  p.any (fun t => t.1 = targetMono deg var && decide (0 < t.2))

theorem evalPoly4_nil (x : Fin 4 → ℝ) : evalPoly4 [] x = 0 := by simp [evalPoly4]
theorem evalPoly4_cons (t : Mono × Int) (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (t :: p) x = termEval t x + evalPoly4 p x := by rfl

theorem evalPoly4_append (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (p ++ q) x = evalPoly4 p x + evalPoly4 q x := by
  induction p with
  | nil => simp [evalPoly4]
  | cons t p ih => simp [evalPoly4, ih, add_assoc]

private theorem eval_emitTerm (t : Mono × Int) (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (emitTerm t p) x = termEval t x + evalPoly4 p x := by
  unfold emitTerm
  split
  · rename_i h
    simp [termEval, h]
  · rfl

private theorem eval_insertWith (t : Mono × Int) (rest : Poly4 → Poly4)
    (x : Fin 4 → ℝ) (v : ℝ) (hr : ∀ q, evalPoly4 (rest q) x = v + evalPoly4 q x)
    (p : Poly4) :
    evalPoly4 (insertWith t rest p) x = termEval t x + (v + evalPoly4 p x) := by
  induction p with
  | nil => rw [insertWith, eval_emitTerm, hr]
  | cons b q ih =>
    rw [insertWith]
    split
    · rw [eval_emitTerm, hr]
    · split
      · rename_i h
        rw [eval_emitTerm, hr, evalPoly4_cons]
        simp only [termEval, h, Int.cast_add]
        ring
      · rw [evalPoly4_cons, ih, evalPoly4_cons]
        ring

theorem evalPoly4_insertTerm (t : Mono × Int) (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (insertTerm t p) x = termEval t x + evalPoly4 p x := by
  simpa [insertTerm] using eval_insertWith t (fun q => q) x 0 (by simp) p

theorem evalPoly4_normalize (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (normalize p) x = evalPoly4 p x := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change evalPoly4 (insertTerm t (normalize p)) x = _
    rw [evalPoly4_insertTerm, ih, evalPoly4_cons]

private theorem eval_mergeTerms (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (mergeTerms p q) x = evalPoly4 p x + evalPoly4 q x := by
  induction p generalizing q with
  | nil => simp [mergeTerms, evalPoly4]
  | cons t p ih =>
    rw [mergeTerms, eval_insertWith t _ x _ ih, evalPoly4_cons, add_assoc]

theorem evalPoly4_addNorm (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (addNorm p q) x = evalPoly4 p x + evalPoly4 q x := by
  rw [addNorm, eval_mergeTerms, evalPoly4_normalize, evalPoly4_normalize]

theorem evalPoly4_add (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (add p q) x = evalPoly4 p x + evalPoly4 q x :=
  evalPoly4_addNorm p q x

theorem evalPoly4_neg (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (neg p) x = -evalPoly4 p x := by
  induction p with
  | nil => simp [neg, evalPoly4]
  | cons t p ih =>
      simp [neg, evalPoly4, termEval, ih]
      ring

theorem evalPoly4_subNorm (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (subNorm p q) x = evalPoly4 p x - evalPoly4 q x := by
  rw [subNorm, evalPoly4_addNorm, evalPoly4_neg, sub_eq_add_neg]

theorem evalPoly4_sub (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (sub p q) x = evalPoly4 p x - evalPoly4 q x :=
  evalPoly4_subNorm p q x

theorem evalPoly4_scale (k : Int) (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (scaleInt k p) x = (k : ℝ) * evalPoly4 p x := by
  induction p with
  | nil => simp [scaleInt, evalPoly4]
  | cons t p ih =>
      simp [scaleInt, eval_emitTerm, evalPoly4, termEval, ih, Int.cast_mul]
      ring

private theorem eval_map_mul (a : Mono × Int) (q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (q.map (fun b => (Mono.add a.1 b.1, a.2 * b.2))) x =
      termEval a x * evalPoly4 q x := by
  induction q with
  | nil => simp [evalPoly4]
  | cons b q ih =>
      simp only [List.map_cons, evalPoly4]
      rw [ih]
      simp [termEval, Mono.eval, Mono.add, Int.cast_mul, pow_add]
      ring

private theorem eval_carryProduct (p : Poly4) (qs : List Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 ((carryProduct p qs).foldr mergeTerms []) x =
      evalPoly4 p x + evalPoly4 (qs.foldr mergeTerms []) x := by
  induction qs generalizing p with
  | nil => simp [carryProduct, eval_mergeTerms]
  | cons q qs ih =>
    cases q with
    | nil => simp [carryProduct, eval_mergeTerms, evalPoly4]
    | cons b q =>
      simp only [carryProduct, List.foldr_cons, eval_mergeTerms, ih, evalPoly4_nil, zero_add,
        add_assoc]

private theorem eval_products (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 ((products p q).foldr mergeTerms []) x = evalPoly4 p x * evalPoly4 q x := by
  induction p with
  | nil => simp [products, evalPoly4]
  | cons a p ih =>
    change evalPoly4 ((carryProduct (timesTerm a q) (products p q)).foldr mergeTerms []) x = _
    rw [eval_carryProduct, ih, timesTerm, eval_map_mul, evalPoly4_cons, add_mul]

theorem evalPoly4_mulNorm (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (mulNorm p q) x = evalPoly4 p x * evalPoly4 q x := by
  rw [mulNorm, eval_products, evalPoly4_normalize, evalPoly4_normalize]

theorem evalPoly4_mul (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (mul p q) x = evalPoly4 p x * evalPoly4 q x :=
  evalPoly4_mulNorm p q x

theorem evalPoly4_divExact (p : Poly4) (k : Int) (_hk : k ≠ 0)
    (hdiv : ∀ t ∈ p, k ∣ t.2) (x : Fin 4 → ℝ) :
    (k : ℝ) * evalPoly4 (divExact p k) x = evalPoly4 p x := by
  rw [divExact, evalPoly4_normalize]
  induction p with
  | nil => simp [divideTerms, evalPoly4]
  | cons t p ih =>
      simp only [divideTerms, evalPoly4]
      have ht : k ∣ t.2 := hdiv t (by simp)
      have hp : ∀ u ∈ p, k ∣ u.2 := by
        intro u hu
        exact hdiv u (by simp [hu])
      have hd : t.2 / k * k = t.2 := Int.ediv_mul_cancel ht
      have hdR : ((t.2 / k : Int) : ℝ) * (k : ℝ) = (t.2 : ℝ) := by
        exact_mod_cast hd
      have hi := ih hp
      dsimp [termEval]
      have hkr : (k : ℝ) * ((t.2 / k : Int) : ℝ) = (t.2 : ℝ) := by
        rw [mul_comm]; exact hdR
      calc
        (k : ℝ) * (((t.2 / k : Int) : ℝ) * Mono.eval t.1 x +
            evalPoly4 (divideTerms p k) x) =
            ((k : ℝ) * ((t.2 / k : Int) : ℝ)) * Mono.eval t.1 x +
              (k : ℝ) * evalPoly4 (divideTerms p k) x := by ring
        _ = (t.2 : ℝ) * Mono.eval t.1 x + evalPoly4 p x := by rw [hkr, hi]

theorem evalPoly4_nonneg {p : Poly4} {x : Fin 4 → ℝ}
    (hp : allNonneg p = true) (hx : ∀ i, 0 ≤ x i) : 0 ≤ evalPoly4 p x := by
  induction p with
  | nil => simp [evalPoly4]
  | cons t p ih =>
      have hs : 0 ≤ t.2 ∧ allNonneg p = true := by simpa [allNonneg] using hp
      rw [evalPoly4_cons]
      have hm : 0 ≤ Mono.eval t.1 x := by
        dsimp [Mono.eval]
        have h0 : 0 ≤ x 0 ^ t.1.e0 := pow_nonneg (hx 0) _
        have h1 : 0 ≤ x 1 ^ t.1.e1 := pow_nonneg (hx 1) _
        have h2 : 0 ≤ x 2 ^ t.1.e2 := pow_nonneg (hx 2) _
        have h3 : 0 ≤ x 3 ^ t.1.e3 := pow_nonneg (hx 3) _
        exact mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3
      exact add_nonneg (mul_nonneg (by exact_mod_cast hs.1) hm) (ih hs.2)

theorem evalPoly4_eq_zero {p : Poly4} {x : Fin 4 → ℝ}
    (hp : isZero p = true) : evalPoly4 p x = 0 := by
  induction p with
  | nil => simp [evalPoly4]
  | cons t p ih =>
      have hs : t.2 = 0 ∧ isZero p = true := by simpa [isZero] using hp
      rw [evalPoly4_cons]
      simp [termEval, hs.1, ih hs.2]

theorem evalPoly4_pos_of_purePos {p : Poly4} {x : Fin 4 → ℝ}
    {deg : Nat} {var : Fin 4}
    (hp : allNonneg p = true) (hx : ∀ i, 0 ≤ x i) (hxv : 0 < x var)
    (hpos : purePos p deg var = true) : 0 < evalPoly4 p x := by
  induction p with
  | nil => simp [purePos] at hpos
  | cons t p ih =>
      have hall : 0 ≤ t.2 ∧ allNonneg p = true := by simpa [allNonneg] using hp
      have hany : (t.1 = targetMono deg var ∧ 0 < t.2) ∨ purePos p deg var = true := by
        simpa [purePos] using hpos
      rw [evalPoly4_cons]
      cases hany with
      | inl h =>
          have hm : 0 < Mono.eval t.1 x := by
            rw [h.1]
            fin_cases var
            · simpa [Mono.eval, targetMono] using (pow_pos hxv deg)
            · simpa [Mono.eval, targetMono] using (pow_pos hxv deg)
            · simpa [Mono.eval, targetMono] using (pow_pos hxv deg)
            · simpa [Mono.eval, targetMono] using (pow_pos hxv deg)
          exact add_pos_of_pos_of_nonneg
            (mul_pos (by exact_mod_cast h.2) hm)
            (evalPoly4_nonneg hall.2 hx)
      | inr h =>
          have ht : 0 ≤ termEval t x := by
            dsimp [termEval]
            have h0 : 0 ≤ x 0 ^ t.1.e0 := pow_nonneg (hx 0) _
            have h1 : 0 ≤ x 1 ^ t.1.e1 := pow_nonneg (hx 1) _
            have h2 : 0 ≤ x 2 ^ t.1.e2 := pow_nonneg (hx 2) _
            have h3 : 0 ≤ x 3 ^ t.1.e3 := pow_nonneg (hx 3) _
            exact mul_nonneg (by exact_mod_cast hall.1)
              (mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3)
          exact add_pos_of_nonneg_of_pos ht (ih hall.2 h)

theorem polyGcd_dvd (p : Poly4) (t : Mono × Int) (ht : t ∈ p) :
    polyGcd p ∣ t.2.natAbs := by
  induction p with
  | nil => simp at ht
  | cons b p ih =>
    rw [polyGcd]
    rcases List.mem_cons.mp ht with rfl | h
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih h)

theorem primitiveScale_pos (p : Poly4) : 0 < primitiveScale p :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem primitiveScale_dvd (p : Poly4) (t : Mono × Int) (ht : t ∈ p) :
    (primitiveScale p : Int) ∣ t.2 := by
  rw [Int.natCast_dvd, primitiveScale]
  rcases le_total 1 (polyGcd p) with h | h
  · rw [max_eq_right h]
    exact polyGcd_dvd p t ht
  · rw [max_eq_left h]
    exact one_dvd _

theorem evalPoly4_primitive (p : Poly4) (x : Fin 4 → ℝ) :
    0 < (primitiveScale p : ℝ) ∧
      (primitiveScale p : ℝ) * evalPoly4 (primitive p) x = evalPoly4 p x := by
  have hp := primitiveScale_pos p
  refine ⟨by exact_mod_cast hp, ?_⟩
  simpa only [primitive, Int.cast_natCast] using
    evalPoly4_divExact p (primitiveScale p) (by omega) (primitiveScale_dvd p) x

theorem primitive_eval (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (primitive p) x * (primitiveScale p : ℝ) = evalPoly4 p x := by
  rw [mul_comm, (evalPoly4_primitive p x).2]

/-! ## Simplex coordinates and exact edge subdivision -/

/-- The coordinates of the failure point in the unit simplex. -/
noncomputable def pt (s : Game7.FinalClosure.ScalarState) : Fin 4 → ℝ :=
  if s.large then ![2 * s.b, 2 * s.y, 2 * s.e, 2 * (s.a - 1 / 2)]
  else ![2 * s.r, 2 * (s.b - s.r), 2 * (s.y - s.y0), 2 * s.e]

theorem y0_nonneg (s : Game7.FinalClosure.ScalarState) : 0 ≤ s.y0 := by
  rw [s.hy0_eq]
  cases h : s.large
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [(s.hregime_small h).1]
  · simp

theorem y_pos (s : Game7.FinalClosure.ScalarState) : 0 < s.y :=
  lt_of_le_of_lt (y0_nonneg s) s.hy_gt_y0

theorem e_pos (s : Game7.FinalClosure.ScalarState) : 0 < s.e := by
  rw [s.he_eq]
  exact sub_pos.mpr s.hy_lt_c

theorem pt_nonneg (s : Game7.FinalClosure.ScalarState) (i : Fin 4) : 0 ≤ pt s i := by
  cases h : s.large
  · have ha := (s.hregime_small h).1
    fin_cases i <;> simp [pt, h] <;>
      linarith [s.hr_pos, s.hr_eq, s.hsum_abc, s.hy_gt_y0, e_pos s]
  · have ha := s.hregime_large h
    fin_cases i <;> simp [pt, h] <;> linarith [s.hb_pos, y_pos s, e_pos s]

theorem pt_sum_one (s : Game7.FinalClosure.ScalarState) : ∑ i, pt s i = 1 := by
  have h0 := s.hy0_eq
  cases h : s.large <;> simp [pt, h, Fin.sum_univ_four] at h0 ⊢ <;>
    linarith [s.hsum_abc, s.he_eq]

/-- An exact integer tetrahedral cell with a common positive denominator. -/
structure Cell where
  v : Fin 4 → (Fin 4 → Int)
  scale : Nat
  scale_pos : 0 < scale := by decide

def edgeI (e : Edge) : Fin 4 := ⟨e.i, e.valid.1⟩
def edgeJ (e : Edge) : Fin 4 := ⟨e.j, e.valid.2.1⟩

def rootCell : Cell :=
  ⟨fun j i => if j = i then 1 else 0, 1, by decide⟩

def Cell.represents (c : Cell) (p x : Fin 4 → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ (∑ j, x j = 1) ∧
    (∀ i, p i = (∑ j, (c.v j i : ℝ) * x j) / (c.scale : ℝ))

def Cell.covers (c : Cell) (p : Fin 4 → ℝ) : Prop :=
  ∃ x, c.represents p x

theorem rootCell_covers (s : Game7.FinalClosure.ScalarState) : rootCell.covers (pt s) := by
  refine ⟨pt s, pt_nonneg s, pt_sum_one s, ?_⟩
  intro i
  simp [rootCell, ite_mul]

/-- Replace slot i by (a vᵢ + b vⱼ)/(a+b), keeping a common integer scale. -/
def Cell.replace (c : Cell) (i j : Fin 4) (a b : Nat) (ha : 0 < a) : Cell :=
  ⟨fun k r => if k = i then a * c.v i r + b * c.v j r else ((a + b : Nat) : Int) * c.v k r,
    (a + b) * c.scale, Nat.mul_pos (by omega) c.scale_pos⟩

def Edge.ratioNum (e : Edge) : Nat := if e.twoThirds then 2 else 1

theorem Edge.ratioNum_pos (e : Edge) : 0 < e.ratioNum := by
  unfold ratioNum
  split <;> decide

/-- Both children use precisely (vᵢ + p vⱼ)/(1+p), including when p = 2.
On the right the slot and its coefficient are swapped together. -/
def Cell.divide (c : Cell) (e : Edge) : Cell × Cell :=
  (c.replace (edgeI e) (edgeJ e) 1 e.ratioNum (by decide),
   c.replace (edgeJ e) (edgeI e) e.ratioNum 1 e.ratioNum_pos)

private theorem sum_replace_two {i j : Fin 4} (hij : i ≠ j) (f g : Fin 4 → ℝ)
    (hoff : ∀ k, k ≠ i → k ≠ j → f k = g k)
    (hon : f i + f j = g i + g j) : ∑ k, f k = ∑ k, g k := by
  calc
    ∑ k, f k = ∑ k, (g k + (if k = i then f i - g i else 0) +
          (if k = j then f j - g j else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : k = i
      · subst k
        simp [hij]
      by_cases hj : k = j
      · subst k
        simp [hij.symm]
      · simp [hi, hj, hoff k hi hj]
    _ = ∑ k, g k := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith

private theorem Cell.replace_covers {c : Cell} {p x : Fin 4 → ℝ}
    {i j : Fin 4} (hij : i ≠ j) {a b : Nat} (ha : 0 < a)
    (h : c.represents p x) (hle : (b : ℝ) * x i ≤ a * x j) :
    (c.replace i j a b ha).covers p := by
  obtain ⟨hx, hsum, hp⟩ := h
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hab : 0 < (a : ℝ) + b := by positivity
  let u : Fin 4 → ℝ := fun k => if k = i then ((a : ℝ) + b) * x i / a
    else if k = j then x j - b * x i / a else x k
  have ui : u i = ((a : ℝ) + b) * x i / a := by simp [u]
  have uj : u j = x j - b * x i / a := by simp [u, hij.symm]
  have uk : ∀ k, k ≠ i → k ≠ j → u k = x k := by
    intro k hi hj
    simp [u, hi, hj]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro k
    by_cases hi : k = i
    · rw [hi, ui]
      exact div_nonneg (mul_nonneg hab.le (hx i)) ha'.le
    by_cases hj : k = j
    · rw [hj, uj]
      exact sub_nonneg.mpr ((div_le_iff₀ ha').mpr (by rwa [mul_comm (x j)]))
    · rw [uk k hi hj]
      exact hx k
  · refine (sum_replace_two hij u x uk ?_).trans hsum
    rw [ui, uj]
    field_simp
    ring
  · intro r
    let d := c.replace i j a b ha
    have hnum : ∑ k, (d.v k r : ℝ) * u k =
        ∑ k, ((a : ℝ) + b) * ((c.v k r : ℝ) * x k) := by
      apply sum_replace_two hij
      · intro k hi hj
        rw [uk k hi hj]
        simp [d, Cell.replace, hi, mul_assoc]
      · rw [ui, uj]
        simp [d, Cell.replace, hij.symm]
        field_simp
        ring
    change p r = (∑ k, (d.v k r : ℝ) * u k) / (d.scale : ℝ)
    rw [hp, hnum, ← Finset.mul_sum]
    simp only [d, Cell.replace, Nat.cast_mul, Nat.cast_add]
    rw [mul_div_mul_left _ _ hab.ne']

theorem Cell.divide_covers {c : Cell} {p : Fin 4 → ℝ} (e : Edge)
    (h : c.covers p) : (c.divide e).1.covers p ∨ (c.divide e).2.covers p := by
  obtain ⟨x, hx⟩ := h
  have hij : edgeI e ≠ edgeJ e := fun heq => e.valid.2.2 (congrArg Fin.val heq)
  rcases le_total ((e.ratioNum : ℝ) * x (edgeI e)) (((1 : Nat) : ℝ) * x (edgeJ e)) with h | h
  · exact Or.inl (Cell.replace_covers hij (a := 1) (b := e.ratioNum) (by decide) hx h)
  · exact Or.inr (Cell.replace_covers hij.symm (b := 1) e.ratioNum_pos hx h)

def Cell.toPoly (c : Cell) (i : Fin 4) : Poly4 :=
  normalize [(Mono.basis 0, c.v 0 i), (Mono.basis 1, c.v 1 i),
             (Mono.basis 2, c.v 2 i), (Mono.basis 3, c.v 3 i)]

theorem Cell.eval_toPoly {c : Cell} {p x : Fin 4 → ℝ}
    (h : c.represents p x) (i : Fin 4) :
    evalPoly4 (c.toPoly i) x = (c.scale : ℝ) * p i := by
  have hd : (c.scale : ℝ) ≠ 0 := by exact_mod_cast c.scale_pos.ne'
  rw [h.2.2 i, mul_div_cancel₀ _ hd, Cell.toPoly, evalPoly4_normalize]
  simp [Fin.sum_univ_four, evalPoly4, termEval, Mono.basis, Mono.eval, add_assoc]

/-! ## Homogeneous coordinates and affine rows -/

local infixl:65 " +ₚ " => add
local infixl:65 " -ₚ " => sub
local infixl:70 " *ₚ " => mul
local infixr:73 " •ₚ " => scaleInt

def D_ext : Int := 3 * 50000000000000
def CD_ext : Int := 3 * 3354931486887

theorem D_ext_pos : 0 < (D_ext : ℝ) := by norm_num [D_ext]

theorem CD_ext_eq : (CD_ext : ℝ) = (D_ext : ℝ) * C_ext := by
  norm_num [CD_ext, D_ext, C_ext, C_ext_rat]

theorem D_ext_third : ((D_ext / 3 : Int) : ℝ) = (D_ext : ℝ) / 3 := by
  norm_num [D_ext]

/-- Homogeneous forms in the local barycentric coordinates. The letter N
denotes twice the sum of the four unnormalized coordinates. -/
structure Forms where
  half : Poly4
  N : Poly4
  a : Poly4
  b : Poly4
  c : Poly4
  d : Poly4
  r : Poly4
  y : Poly4
  y0 : Poly4
  e : Poly4
  P : Poly4
  R : Poly4
  cost : Poly4

def Forms.make (indep large : Bool) (half b c e : Poly4) : Forms :=
  let N := 2 •ₚ half
  let a := N -ₚ b -ₚ c
  ⟨half, N, a, b, c, N -ₚ c, half -ₚ c, c -ₚ e, if large then [] else half -ₚ a,
    e, if indep then a else b, if indep then b else a, CD_ext •ₚ (N *ₚ N)⟩

def Cell.forms (cell : Cell) (indep large : Bool) : Forms :=
  let u := cell.toPoly 0
  let v := cell.toPoly 1
  let w := cell.toPoly 2
  let t := cell.toPoly 3
  let half := u +ₚ v +ₚ w +ₚ t
  if large then Forms.make indep large half u (v +ₚ w) w
  else Forms.make indep large half (u +ₚ v) (v +ₚ w +ₚ t) t

/-- All forms are evaluated at the *same* barycentric witness. -/
structure Forms.Eval (f : Forms) (s : Game7.FinalClosure.ScalarState) (x : Fin 4 → ℝ) (n : ℝ) : Prop where
  pos : 0 < n
  half : evalPoly4 f.half x = n * (1 / 2)
  N : evalPoly4 f.N x = n
  a : evalPoly4 f.a x = n * s.a
  b : evalPoly4 f.b x = n * s.b
  c : evalPoly4 f.c x = n * s.c
  d : evalPoly4 f.d x = n * s.d
  r : evalPoly4 f.r x = n * s.r
  y : evalPoly4 f.y x = n * s.y
  y0 : evalPoly4 f.y0 x = n * s.y0
  e : evalPoly4 f.e x = n * (s.c - s.y)
  P : evalPoly4 f.P x = n * (if s.indep then s.a else s.b)
  R : evalPoly4 f.R x = n * (if s.indep then s.b else s.a)
  cost : evalPoly4 f.cost x = (D_ext : ℝ) * n ^ 2 * C_ext

private theorem Forms.eval_make {s : Game7.FinalClosure.ScalarState} {x : Fin 4 → ℝ} {n : ℝ}
    {half b c e : Poly4} (hn : 0 < n) (hh : evalPoly4 half x = n * (1 / 2))
    (hb : evalPoly4 b x = n * s.b) (hc : evalPoly4 c x = n * s.c)
    (he : evalPoly4 e x = n * (s.c - s.y)) :
    (Forms.make s.indep s.large half b c e).Eval s x n := by
  have hN : evalPoly4 (2 •ₚ half) x = n := by rw [evalPoly4_scale, hh]; norm_num; ring
  have ha : evalPoly4 (2 •ₚ half -ₚ b -ₚ c) x = n * s.a := by
    rw [evalPoly4_sub, evalPoly4_sub, hN, hb, hc]
    linear_combination -n * s.hsum_abc
  refine ⟨hn, hh, hN, ha, hb, hc, ?_, ?_, ?_, ?_, he, ?_, ?_, ?_⟩
  · simp only [make, evalPoly4_sub, hN, hc, s.hd_eq]
    ring
  · simp only [make, evalPoly4_sub, hh, hc, s.hr_eq]
    ring
  · simp only [make, evalPoly4_sub, hc, he]
    ring
  · simp only [make, s.hy0_eq]
    split
    · simp [evalPoly4_nil]
    · rw [evalPoly4_sub, hh, ha]
      ring
  · simp only [make]
    split <;> first | exact ha | exact hb
  · simp only [make]
    split <;> first | exact ha | exact hb
  · simp only [make, evalPoly4_scale, evalPoly4_mul, hh, CD_ext_eq, Int.cast_ofNat]
    ring

theorem Cell.eval_forms {cell : Cell} {s : Game7.FinalClosure.ScalarState} {x : Fin 4 → ℝ}
    (h : cell.represents (pt s) x) :
    (cell.forms s.indep s.large).Eval s x (2 * cell.scale) := by
  have hn : 0 < (2 : ℝ) * cell.scale := by
    have := cell.scale_pos
    positivity
  have hh : evalPoly4 (cell.toPoly 0 +ₚ cell.toPoly 1 +ₚ cell.toPoly 2 +ₚ cell.toPoly 3) x =
      (2 * cell.scale : ℝ) * (1 / 2) := by
    have hsum := pt_sum_one s
    rw [Fin.sum_univ_four] at hsum
    simp only [evalPoly4_add, eval_toPoly h]
    linear_combination (cell.scale : ℝ) * hsum
  have h0 := s.hy0_eq
  unfold forms
  dsimp only
  split
  · rename_i hl
    refine Forms.eval_make hn hh ?_ ?_ ?_ <;>
      simp [evalPoly4_add, eval_toPoly h, pt, hl, s.he_eq] <;> ring
  · rename_i hl
    simp [hl] at h0
    refine Forms.eval_make hn hh ?_ ?_ ?_ <;>
      simp [evalPoly4_add, eval_toPoly h, pt, hl, s.he_eq, s.hr_eq, h0] <;>
      first | ring1 | linear_combination (2 * (cell.scale : ℝ)) * s.hsum_abc

/-- Degree and the four coefficient polynomials of L + Gg + Hh + Zz. -/
structure PolyRow where
  deg : Nat
  L : Poly4
  G : Poly4
  H : Poly4
  Z : Poly4

namespace PolyRow

def plus (u v : PolyRow) : PolyRow :=
  ⟨u.deg, u.L +ₚ v.L, u.G +ₚ v.G, u.H +ₚ v.H, u.Z +ₚ v.Z⟩

def times (u : PolyRow) (p : Poly4) (d : Nat) : PolyRow :=
  ⟨u.deg + d, u.L *ₚ p, u.G *ₚ p, u.H *ₚ p, u.Z *ₚ p⟩

def scale (u : PolyRow) (k : Int) : PolyRow :=
  ⟨u.deg, k •ₚ u.L, k •ₚ u.G, k •ₚ u.H, k •ₚ u.Z⟩

def shift (u : PolyRow) (f : Poly4) : PolyRow :=
  {u with L := u.L +ₚ f, Z := u.Z -ₚ 4 •ₚ f}

def zeroEnd (u : PolyRow) : PolyRow := {u with Z := []}

def thirdEnd (u : PolyRow) : PolyRow :=
  ⟨u.deg, 3 •ₚ u.L +ₚ u.Z, 3 •ₚ u.G, 3 •ₚ u.H, []⟩

def eval0 (u : PolyRow) (x : Fin 4 → ℝ) (g h : ℝ) : ℝ :=
  evalPoly4 u.L x + evalPoly4 u.G x * g + evalPoly4 u.H x * h

def eval (u : PolyRow) (x : Fin 4 → ℝ) (g h z : ℝ) : ℝ :=
  u.eval0 x g h + evalPoly4 u.Z x * z

variable (u v : PolyRow) (x : Fin 4 → ℝ) (g h z : ℝ)

theorem eval_plus : (u.plus v).eval x g h z = u.eval x g h z + v.eval x g h z := by
  simp only [plus, eval, eval0, evalPoly4_add]
  ring

theorem eval_times (p : Poly4) (d : Nat) :
    (u.times p d).eval x g h z = u.eval x g h z * evalPoly4 p x := by
  simp only [times, eval, eval0, evalPoly4_mul]
  ring

theorem eval_scale (k : Int) :
    (u.scale k).eval x g h z = (k : ℝ) * u.eval x g h z := by
  simp only [scale, eval, eval0, evalPoly4_scale]
  ring

theorem eval_shift (f : Poly4) :
    (u.shift f).eval x g h z = u.eval x g h z + evalPoly4 f x * (1 - 4 * z) := by
  simp only [shift, eval, eval0, evalPoly4_add, evalPoly4_sub, evalPoly4_scale, Int.cast_ofNat]
  ring

theorem eval_zeroEnd : u.zeroEnd.eval x g h z = u.eval0 x g h := by
  simp [zeroEnd, eval, eval0, evalPoly4_nil]

theorem eval0_thirdEnd :
    u.thirdEnd.eval0 x g h = 3 * u.eval0 x g h + evalPoly4 u.Z x := by
  simp only [thirdEnd, eval0, evalPoly4_add, evalPoly4_scale, Int.cast_ofNat]
  ring

theorem eval_thirdEnd : u.thirdEnd.eval x g h z = 3 * u.eval0 x g h + evalPoly4 u.Z x := by
  rw [eval, eval0_thirdEnd]
  simp [thirdEnd, evalPoly4_nil]

end PolyRow

/-! ## The twenty exterior slots -/

namespace Forms

/-- Homogenized χ, with the marked independent side selected by the low bit. -/
def chiPoly (indep : Bool) (x t : Poly4) : Poly4 :=
  let q := if indep then t else x
  q *ₚ q

def density (f : Forms) : PolyRow :=
  ⟨2, D_ext •ₚ (f.d *ₚ f.c) -ₚ 4 •ₚ f.cost,
    D_ext •ₚ (f.R *ₚ f.R), D_ext •ₚ (f.a *ₚ f.b), (-D_ext) •ₚ (f.c *ₚ f.c)⟩

def left (f : Forms) (indep : Bool) (q : Poly4) : PolyRow :=
  let m := f.half -ₚ q
  ⟨2, D_ext •ₚ (m *ₚ q) -ₚ f.cost, D_ext •ₚ (chiPoly indep m []), [],
    D_ext •ₚ (q *ₚ q)⟩

def right (f : Forms) (indep : Bool) (q : Poly4) : PolyRow :=
  let n := f.a -ₚ (f.half -ₚ q)
  let e := f.c -ₚ q
  ⟨2, D_ext •ₚ ((n +ₚ f.b) *ₚ e) -ₚ f.cost, D_ext •ₚ (chiPoly indep n f.b),
    D_ext •ₚ (n *ₚ f.b), D_ext •ₚ (e *ₚ (e -ₚ 2 •ₚ f.c))⟩

def other (f : Forms) (indep : Bool) : PolyRow :=
  ⟨3, f.b *ₚ (D_ext •ₚ (f.r *ₚ f.c) -ₚ f.cost),
    D_ext •ₚ (f.b *ₚ chiPoly indep [] f.r), [],
    D_ext •ₚ (f.c *ₚ f.c *ₚ (f.b -ₚ 2 •ₚ f.r))⟩

def initial (f : Forms) (indep : Bool) : PolyRow :=
  let u := f.right indep f.y0
  {u with L := u.L +ₚ D_ext •ₚ ((f.half -ₚ f.y0) *ₚ (f.c -ₚ f.y0))}

/-- Slots 0–9. In 4–8 the two opposite cut multipliers cancel the missing
cross-edge density. Each summand has the displayed common degree. -/
def base (f : Forms) (indep : Bool) : Nat → PolyRow
  | 0 => f.density
  | 1 => f.left indep f.y
  | 2 => f.left indep f.c
  | 3 => ((f.left indep f.y).times f.e 1).plus ((f.right indep f.y).times f.y 1)
  | 4 => ((f.left indep f.y).times ((f.half -ₚ f.y0) *ₚ (f.c -ₚ f.y0)) 2).plus
      ((f.right indep f.y0).times ((f.half -ₚ f.y) *ₚ f.y) 2)
  | 5 => ((f.left indep f.c).times ((f.half -ₚ f.y) *ₚ f.e) 2).plus
      ((f.right indep f.y).times (f.r *ₚ f.c) 2)
  | 6 => ((f.left indep f.c).times ((f.half -ₚ f.y0) *ₚ (f.c -ₚ f.y0)) 2).plus
      ((f.right indep f.y0).times (f.r *ₚ f.c) 2)
  | 7 => ((f.left indep f.y).times (f.a *ₚ f.r *ₚ f.c) 3).plus
      ((f.other indep).times ((f.half -ₚ f.y) *ₚ f.y) 2)
  | 8 => ((f.left indep f.c).times (f.a *ₚ f.r *ₚ f.c) 3).plus
      ((f.other indep).times (f.r *ₚ f.c) 2)
  | _ => f.initial indep

def kappa (f : Forms) : Nat → Poly4
  | 0 => f.c
  | 1 | 2 => []
  | 3 => f.e *ₚ f.y
  | 4 => (f.half -ₚ f.y) *ₚ f.y *ₚ (f.c -ₚ f.y0)
  | 5 => f.r *ₚ f.c *ₚ f.e
  | 6 => f.r *ₚ f.c *ₚ (f.c -ₚ f.y0)
  | 7 => (f.half -ₚ f.y) *ₚ f.y *ₚ (f.r *ₚ f.c)
  | 8 => f.r *ₚ f.c *ₚ (f.r *ₚ f.c)
  | _ => f.c -ₚ f.y0

def domain (f : Forms) : Poly4 := f.N -ₚ 3 •ₚ f.c

def row (f : Forms) (indep : Bool) (idx : Nat) : PolyRow :=
  let j := idx % 10
  let u := f.base indep j
  if idx < 10 then u
  else u.shift ((D_ext / 3) •ₚ (f.kappa j *ₚ f.domain))

variable {f : Forms} {s : Game7.FinalClosure.ScalarState} {x : Fin 4 → ℝ} {n : ℝ}

theorem eval_domain (hf : f.Eval s x n) :
    evalPoly4 f.domain x = n * (1 - 3 * s.c) := by
  rw [domain, evalPoly4_sub, hf.N, evalPoly4_scale, hf.c]
  push_cast
  ring

private theorem eval_chiPoly {p q : Poly4} {a b : ℝ}
    (hp : evalPoly4 p x = n * a) (hq : evalPoly4 q x = n * b) (indep : Bool) :
    evalPoly4 (chiPoly indep p q) x = n ^ 2 * chi indep a b := by
  cases indep <;> simp [chiPoly, chi, evalPoly4_mul, hp, hq] <;> ring

private theorem eval_density (hf : f.Eval s x n) (g h z : ℝ) :
    f.density.eval x g h z =
      (D_ext : ℝ) * n ^ 2 * rowJ C_ext s.a s.b s.c s.d (if s.indep then s.b else s.a) g h z := by
  simp only [density, PolyRow.eval, PolyRow.eval0, evalPoly4_scale, evalPoly4_sub,
    evalPoly4_mul, hf.cost, hf.d, hf.c, hf.b, hf.a, hf.R, rowJ, Int.cast_neg, Int.cast_ofNat]
  ring

private theorem eval_left (hf : f.Eval s x n) {q : Poly4} {y : ℝ}
    (hq : evalPoly4 q x = n * y) (g h z : ℝ) :
    (f.left s.indep q).eval x g h z = (D_ext : ℝ) * n ^ 2 * rowL s.indep C_ext y g z := by
  have hm : evalPoly4 (f.half -ₚ q) x = n * (1 / 2 - y) := by
    rw [evalPoly4_sub, hf.half, hq, mul_sub]
  have hz : evalPoly4 [] x = n * 0 := by simp [evalPoly4_nil]
  simp only [left, PolyRow.eval, PolyRow.eval0, evalPoly4_scale, evalPoly4_mul,
    eval_chiPoly hm hz, evalPoly4_sub, hf.half, hq, hf.cost, evalPoly4_nil, rowL]
  ring

private theorem eval_right (hf : f.Eval s x n) {q : Poly4} {y : ℝ}
    (hq : evalPoly4 q x = n * y) (g h z : ℝ) :
    (f.right s.indep q).eval x g h z =
      (D_ext : ℝ) * n ^ 2 * rowU s.indep C_ext s.a s.b s.c y g h z := by
  have hn : evalPoly4 (f.a -ₚ (f.half -ₚ q)) x = n * (s.a - (1 / 2 - y)) := by
    rw [evalPoly4_sub, evalPoly4_sub, hf.half, hf.a, hq, mul_sub, mul_sub]
  simp only [right, PolyRow.eval, PolyRow.eval0, evalPoly4_scale, evalPoly4_mul,
    eval_chiPoly hn hf.b, evalPoly4_sub, evalPoly4_add, hf.half, hf.a, hf.b, hf.c, hq,
    hf.cost, rowU, Int.cast_ofNat]
  ring

private theorem eval_other (hf : f.Eval s x n) (g h z : ℝ) :
    (f.other s.indep).eval x g h z =
      (D_ext : ℝ) * n ^ 3 * rowV s.indep C_ext s.b s.c s.r g z := by
  have hz : evalPoly4 [] x = n * 0 := by simp [evalPoly4_nil]
  simp only [other, PolyRow.eval, PolyRow.eval0, evalPoly4_scale, evalPoly4_mul,
    eval_chiPoly hz hf.r, evalPoly4_sub, hf.b, hf.c, hf.r, hf.cost, evalPoly4_nil,
    rowV, Int.cast_ofNat]
  ring

private theorem eval_initial (hf : f.Eval s x n) (g h z : ℝ) :
    (f.initial s.indep).eval x g h z = (D_ext : ℝ) * n ^ 2 *
      (rowU s.indep C_ext s.a s.b s.c s.y0 g h z + (1 / 2 - s.y0) * (s.c - s.y0)) := by
  rw [mul_add, ← eval_right hf hf.y0]
  simp only [initial, PolyRow.eval, PolyRow.eval0, evalPoly4_add, evalPoly4_scale,
    evalPoly4_mul, evalPoly4_sub, hf.half, hf.y0, hf.c]
  ring

private def degree : Nat → Nat
  | 3 => 3
  | 4 | 5 | 6 => 4
  | 7 | 8 => 5
  | _ => 2

private theorem deg_base (f : Forms) (indep : Bool) (j : Nat) (hj : j < 10) :
    (f.base indep j).deg = degree j := by interval_cases j <;> rfl

set_option maxHeartbeats 1200000 in
private theorem eval_base (hf : f.Eval s x n) (j : Nat) (hj : j < 10) (g h z : ℝ) :
    (f.base s.indep j).eval x g h z = (D_ext : ℝ) * n ^ degree j *
      baseRowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 g h z j := by
  interval_cases j <;>
    simp only [base, degree, baseRowVal, PolyRow.eval_plus, PolyRow.eval_times, eval_density hf,
      eval_left hf hf.y, eval_left hf hf.c, eval_right hf hf.y, eval_right hf hf.y0,
      eval_other hf, eval_initial hf, evalPoly4_mul, evalPoly4_sub, hf.half, hf.a,
      hf.y, hf.y0, hf.c, hf.e, hf.r] <;> ring

set_option maxHeartbeats 600000 in
private theorem eval_kappa (hf : f.Eval s x n) (j : Nat) (hj : j < 10) :
    evalPoly4 (f.kappa j) x * n = n ^ degree j * rowKappa s.c s.r s.y s.y0 j := by
  interval_cases j <;>
    simp only [kappa, degree, rowKappa, evalPoly4_mul, evalPoly4_sub, evalPoly4_nil,
      hf.half, hf.y, hf.y0, hf.c, hf.e, hf.r] <;> ring

theorem eval_row (hf : f.Eval s x n) (idx : Nat) (g h z : ℝ) :
    (f.row s.indep idx).eval x g h z =
      (D_ext : ℝ) * n ^ (f.row s.indep idx).deg *
      rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 g h z idx := by
  have hj : idx % 10 < 10 := Nat.mod_lt _ (by decide)
  have hd := deg_base f s.indep _ hj
  unfold row rowVal
  dsimp only
  split
  · rw [hd, eval_base hf _ hj]
  · rw [PolyRow.eval_shift, eval_base hf _ hj, evalPoly4_scale, evalPoly4_mul,
      D_ext_third, eval_domain hf]
    simp only [PolyRow.shift, hd]
    linear_combination (D_ext : ℝ) * (1 / 3 - s.c) * (1 - 4 * z) * eval_kappa hf _ hj

end Forms

def rowPoly (indep large : Bool) (cell : Cell) (idx : Nat) : PolyRow :=
  (cell.forms indep large).row indep idx

/-- The equality holds even before the triangle-domain check. That check
is needed only to invoke the strict row premise for the selected slot. -/
theorem eval_rowPoly {s : Game7.FinalClosure.ScalarState} {cell : Cell} {x : Fin 4 → ℝ}
    (hx : cell.represents (pt s) x) (idx : Nat) :
    let u := rowPoly s.indep s.large cell idx
    let d := (D_ext : ℝ) * (2 * (cell.scale : ℝ)) ^ u.deg
    0 < d ∧ u.eval x s.g s.h s.z = d *
      rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z idx := by
  have hf := Cell.eval_forms hx
  exact ⟨mul_pos D_ext_pos (pow_pos hf.pos _), Forms.eval_row hf idx s.g s.h s.z⟩

/-! ## Threshold comparison and strict z coefficients -/

section

/-- One choice of barycentric coordinates simultaneously realizes every row. -/
theorem eval_rowPoly_of_covers {s : Game7.FinalClosure.ScalarState} {cell : Cell} (hc : cell.covers (pt s)) :
    ∃ x, cell.represents (pt s) x ∧ ∀ j, ∃ d : ℝ, 0 < d ∧
      (rowPoly s.indep s.large cell j).eval x s.g s.h s.z =
        d * rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z j := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨x, hx, fun j => ⟨_, eval_rowPoly hx j⟩⟩

/-- Lowering the exterior threshold increases each underlying cut expression.
All the cut multipliers on the open path are nonnegative. -/
private theorem base_mono (s : Game7.FinalClosure.ScalarState) (j : Nat) (hj : j < 10) :
    baseRowVal s.indep Game7.FinalClosure.C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z j ≤
      baseRowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z j := by
  have hL (q : ℝ) : rowL s.indep Game7.FinalClosure.C_cert q s.g s.z ≤ rowL s.indep C_ext q s.g s.z := by
    unfold rowL
    linarith only [C_ext_lt_C_cert]
  have hU (q : ℝ) :
      rowU s.indep Game7.FinalClosure.C_cert s.a s.b s.c q s.g s.h s.z ≤
        rowU s.indep C_ext s.a s.b s.c q s.g s.h s.z := by
    unfold rowU
    linarith only [C_ext_lt_C_cert]
  have hV : rowV s.indep Game7.FinalClosure.C_cert s.b s.c s.r s.g s.z ≤
      rowV s.indep C_ext s.b s.c s.r s.g s.z := by
    unfold rowV
    linarith only [mul_lt_mul_of_pos_left C_ext_lt_C_cert s.hb_pos]
  have hy : 0 ≤ s.y := (y_pos s).le
  have he : 0 ≤ s.c - s.y := sub_nonneg.mpr s.hy_lt_c.le
  have he0 : 0 ≤ s.c - s.y0 := sub_nonneg.mpr (s.hy_gt_y0.trans s.hy_lt_c).le
  have hm : 0 ≤ 1 / 2 - s.y := by linarith [s.hr_pos, s.hr_eq, s.hy_lt_c]
  have hm0 : 0 ≤ 1 / 2 - s.y0 := by linarith [s.hy_gt_y0]
  have hm0e0 := mul_nonneg hm0 he0
  have hmy := mul_nonneg hm hy
  have hrc := mul_nonneg s.hr_pos.le s.hc_pos.le
  have harc := mul_nonneg (mul_nonneg s.ha_pos.le s.hr_pos.le) s.hc_pos.le
  interval_cases j <;> simp only [baseRowVal]
  · unfold rowJ
    linarith only [C_ext_lt_C_cert]
  · exact hL _
  · exact hL _
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) he) (mul_le_mul_of_nonneg_left (hU _) hy)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) hm0e0) (mul_le_mul_of_nonneg_left (hU _) hmy)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) (mul_nonneg hm he))
      (mul_le_mul_of_nonneg_left (hU _) hrc)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) hm0e0) (mul_le_mul_of_nonneg_left (hU _) hrc)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) harc) (mul_le_mul_of_nonneg_left hV hmy)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) harc) (mul_le_mul_of_nonneg_left hV hrc)
  · exact add_le_add_left (hU _) _

theorem rowVal_ext_pos_of_cert (s : Game7.FinalClosure.ScalarState) (idx : Nat)
    (hp : 0 < rowVal s.indep Game7.FinalClosure.C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z idx) :
    0 < rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z idx := by
  refine lt_of_lt_of_le hp ?_
  have hm := base_mono s (idx % 10) (Nat.mod_lt _ (by decide))
  unfold rowVal
  dsimp only
  split
  · exact hm
  · exact add_le_add_left hm _

/-- Rows 11 and 12 are already excluded by the Row type. -/
def rowOK (large : Bool) (f : Forms) (r : Row) : Bool :=
  let j := r.index
  decide (large = true → j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 17 ∧ j ≠ 18) &&
    (decide (j < 10) || allNonneg f.domain)

variable {s : Game7.FinalClosure.ScalarState} {cell : Cell} {x : Fin 4 → ℝ}

/-- For a shifted slot the cell-wide check gives the triangle domain.
The remaining deficit after subtracting the triangle charge is nonnegative. -/
theorem row_domain (hx : cell.represents (pt s) x) {r : Row}
    (hok : rowOK s.large (cell.forms s.indep s.large) r = true) (hj : 10 ≤ r.index) :
    s.c ≤ 1 / 3 ∧ 0 ≤ s.delta - (1 / 3 - s.c) * (4 * s.z - 1) := by
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  have ha : allNonneg (cell.forms s.indep s.large).domain = true :=
    hok.2.resolve_left (not_lt.mpr hj)
  have h := evalPoly4_nonneg ha hx.1
  have hf := Cell.eval_forms hx
  rw [Forms.eval_domain hf] at h
  have hthird : s.c ≤ 1 / 3 := by linarith only [nonneg_of_mul_nonneg_right h hf.pos]
  exact ⟨hthird, by linarith only [s.htriangle hthird]⟩

theorem row_pos (hx : cell.represents (pt s) x) {r : Row}
    (hok : rowOK s.large (cell.forms s.indep s.large) r = true) :
    0 < (rowPoly s.indep s.large cell r.index).eval x s.g s.h s.z := by
  have ht := row_domain hx hok
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hp := s.hrows r.index r.valid.1 r.valid.2.1 r.valid.2.2
    hok.1 (fun hj => (ht hj).1)
  obtain ⟨hd, he⟩ := eval_rowPoly hx r.index
  rw [he]
  exact mul_pos hd (rowVal_ext_pos_of_cert s r.index hp)

/-- Extract the actual z coefficient by differencing the two affine evaluations. -/
private noncomputable def slope (s : Game7.FinalClosure.ScalarState) (j : Nat) : ℝ :=
  rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 0 0 1 j -
    rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 0 0 0 j

private theorem eval_Z (hx : cell.represents (pt s) x) (j : Nat) :
    let u := rowPoly s.indep s.large cell j
    evalPoly4 u.Z x = (D_ext : ℝ) * (2 * (cell.scale : ℝ)) ^ u.deg * slope s j := by
  let u := rowPoly s.indep s.large cell j
  have h : evalPoly4 u.Z x = u.eval x 0 0 1 - u.eval x 0 0 0 := by
    simp [PolyRow.eval]
  have hf := Cell.eval_forms hx
  dsimp only
  rw [h]
  unfold u rowPoly slope
  rw [Forms.eval_row hf, Forms.eval_row hf, mul_sub]

def StrictLeft (i : Nat) : Prop := i = 1 ∨ i = 2
def StrictRight (j : Nat) : Prop := j = 0 ∨ j = 3 ∨ j = 9 ∨ j = 10 ∨ j = 13 ∨ j = 19

instance (i : Nat) : Decidable (StrictLeft i) := by unfold StrictLeft; infer_instance
instance (j : Nat) : Decidable (StrictRight j) := by unfold StrictRight; infer_instance

theorem strict_left (hx : cell.represents (pt s) x) {i : Nat} (hi : StrictLeft i) :
    0 < evalPoly4 (rowPoly s.indep s.large cell i).Z x := by
  rw [eval_Z hx i]
  refine mul_pos (mul_pos D_ext_pos (pow_pos (Cell.eval_forms hx).pos _)) ?_
  rcases hi with rfl | rfl
  · simpa [slope, rowVal, baseRowVal, rowL] using pow_pos (y_pos s) 2
  · simpa [slope, rowVal, baseRowVal, rowL] using pow_pos s.hc_pos 2

private theorem strict_right_base (s : Game7.FinalClosure.ScalarState) {j : Nat} (hj : j = 0 ∨ j = 3 ∨ j = 9) :
    baseRowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 0 0 1 j -
      baseRowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 0 0 0 j < 0 ∧
      0 ≤ rowKappa s.c s.r s.y s.y0 j := by
  have hc := s.hc_pos
  have hy := y_pos s
  have he := sub_pos.mpr s.hy_lt_c
  have he0 := sub_pos.mpr (s.hy_gt_y0.trans s.hy_lt_c)
  rcases hj with rfl | rfl | rfl <;> simp only [baseRowVal, rowKappa]
  · refine ⟨?_, hc.le⟩
    unfold rowJ
    linarith only [pow_pos hc 2]
  · refine ⟨?_, (mul_pos he hy).le⟩
    unfold rowL rowU
    linarith only [mul_pos (mul_pos hc he) hy]
  · refine ⟨?_, he0.le⟩
    unfold rowU
    linarith only [mul_pos he0 (add_pos_of_pos_of_nonneg hc (y0_nonneg s))]

theorem strict_right (hx : cell.represents (pt s) x) {j : Nat} (hj : StrictRight j)
    (ht : 10 ≤ j → s.c ≤ 1 / 3) :
    0 < evalPoly4 (neg (rowPoly s.indep s.large cell j).Z) x := by
  rw [evalPoly4_neg, eval_Z hx j, neg_pos]
  refine mul_neg_of_pos_of_neg (mul_pos D_ext_pos (pow_pos (Cell.eval_forms hx).pos _)) ?_
  have hb : j % 10 = 0 ∨ j % 10 = 3 ∨ j % 10 = 9 := by
    unfold StrictRight at hj
    omega
  obtain ⟨hbase, hk⟩ := strict_right_base s hb
  unfold slope rowVal
  dsimp only
  split
  · exact hbase
  · rename_i h
    have hf := mul_nonneg hk (sub_nonneg.mpr (ht (le_of_not_gt h)))
    linarith only [hbase, hf]

end

/-! ## Strictness on simplex faces -/

def all4 (f : Fin 4 → Bool) : Bool := f 0 && f 1 && f 2 && f 3

theorem all4_true {f : Fin 4 → Bool} (h : all4 f = true) (i : Fin 4) : f i = true := by
  simp only [all4, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- A monomial survives on a simplex face if its positive exponents
refer only to coordinates on that face. -/
def Mono.live (m : Mono) (I : Fin 4 → Bool) : Bool :=
  (m.e0 == 0 || I 0) && (m.e1 == 0 || I 1) &&
  (m.e2 == 0 || I 2) && (m.e3 == 0 || I 3)

def live (p : Poly4) (I : Fin 4 → Bool) : Bool :=
  p.any fun t => decide (0 < t.2) && t.1.live I

private theorem positive_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b := by
  rw [mul_pos_iff]
  simp [not_lt.mpr ha, not_lt.mpr hb]

private theorem positive_power {a : ℝ} (ha : 0 ≤ a) (n : Nat) :
    0 < a ^ n ↔ n = 0 ∨ 0 < a := by
  rcases ha.eq_or_lt with h | h
  · subst a
    cases n <;> simp
  · simp [h, pow_pos h n]

private theorem eval_mono_live {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) (m : Mono) :
    0 < m.eval x ↔ m.live (fun i => decide (0 < x i)) = true := by
  have h0 := pow_nonneg (hx 0) m.e0
  have h1 := pow_nonneg (hx 1) m.e1
  have h2 := pow_nonneg (hx 2) m.e2
  have h3 := pow_nonneg (hx 3) m.e3
  rw [Mono.eval, positive_product (mul_nonneg (mul_nonneg h0 h1) h2) h3,
    positive_product (mul_nonneg h0 h1) h2, positive_product h0 h1]
  simp only [positive_power (hx _), Mono.live, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]

theorem eval_live {p : Poly4} {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hp : allNonneg p = true) :
    0 < evalPoly4 p x ↔ live p (fun i => decide (0 < x i)) = true := by
  induction p with
  | nil => simp [evalPoly4_nil, live]
  | cons t p ih =>
    have hs : 0 ≤ t.2 ∧ allNonneg p = true := by simpa [allNonneg] using hp
    have ht : 0 ≤ (t.2 : ℝ) := by exact_mod_cast hs.1
    have hm : 0 ≤ t.1.eval x := mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (hx 0) _) (pow_nonneg (hx 1) _)) (pow_nonneg (hx 2) _)) (pow_nonneg (hx 3) _)
    have hadd : 0 < termEval t x + evalPoly4 p x ↔ 0 < termEval t x ∨ 0 < evalPoly4 p x := by
      have hterm : 0 ≤ termEval t x := mul_nonneg ht hm
      have hrest := evalPoly4_nonneg hs.2 hx
      constructor
      · exact fun h => (lt_or_ge 0 (termEval t x)).imp_right (fun h' => by linarith)
      · exact Or.rec (fun h => add_pos_of_pos_of_nonneg h hrest)
          (fun h => add_pos_of_nonneg_of_pos hterm h)
    rw [evalPoly4_cons, hadd, ih hs.2, termEval, positive_product ht hm, eval_mono_live hx]
    simp [live]

private def both (f : Bool → Bool) : Bool := f false && f true

private theorem both_true {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  cases b
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

private def allFaces (f : (Fin 4 → Bool) → Bool) : Bool :=
  both fun a => both fun b => both fun c => both fun d => f ![a,b,c,d]

private theorem allFaces_true {f : (Fin 4 → Bool) → Bool} (h : allFaces f = true)
    (I : Fin 4 → Bool) : f I = true := by
  have he : ![I 0, I 1, I 2, I 3] = I := by funext i; fin_cases i <;> rfl
  exact he ▸ both_true (both_true (both_true (both_true h (I 0)) (I 1)) (I 2)) (I 3)

def faceStrict (f : Forms) (lo hi : Poly4) : Bool :=
  allNonneg f.r && allNonneg f.b && allNonneg f.e && allNonneg (sub f.y f.y0) &&
    allFaces fun I =>
      !(live f.r I && live f.b I && live f.e I && live (sub f.y f.y0) I) ||
        live lo I || live hi I

private theorem face_strict_sound {f : Forms} {s : Game7.FinalClosure.ScalarState} {x : Fin 4 → ℝ} {n : ℝ}
    (hf : f.Eval s x n) (hx : ∀ i, 0 ≤ x i) {lo hi : Poly4}
    (hl : allNonneg lo = true) (hh : allNonneg hi = true) (h : faceStrict f lo hi = true) :
    0 < evalPoly4 lo x ∨ 0 < evalPoly4 hi x := by
  simp only [faceStrict, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hr, hb⟩, he⟩, hy⟩, hfaces⟩ := h
  have hr' := (eval_live hx hr).mp (by rw [hf.r]; exact mul_pos hf.pos s.hr_pos)
  have hb' := (eval_live hx hb).mp (by rw [hf.b]; exact mul_pos hf.pos s.hb_pos)
  have he' := (eval_live hx he).mp (by rw [hf.e]; exact mul_pos hf.pos (sub_pos.mpr s.hy_lt_c))
  have hy' := (eval_live hx hy).mp (by
    rw [evalPoly4_sub, hf.y, hf.y0, ← mul_sub]
    exact mul_pos hf.pos (sub_pos.mpr s.hy_gt_y0))
  have ha := allFaces_true hfaces (fun i => decide (0 < x i))
  rw [eval_live hx hl, eval_live hx hh]
  simpa [hr', hb', he', hy'] using ha

def strictPair (f : Forms) (i j : Row) (u v : PolyRow) : Bool :=
  decide (StrictLeft i.index) || decide (StrictRight j.index) ||
    (all4 fun k => purePos u.Z u.deg k || purePos (neg v.Z) v.deg k) ||
    faceStrict f u.Z (neg v.Z)

theorem strictPair_sound {s : Game7.FinalClosure.ScalarState} {cell : Cell} {x : Fin 4 → ℝ}
    (hx : cell.represents (pt s) x) {i j : Row}
    (hj : rowOK s.large (cell.forms s.indep s.large) j = true)
    (hl : allNonneg (rowPoly s.indep s.large cell i.index).Z = true)
    (hh : allNonneg (neg (rowPoly s.indep s.large cell j.index).Z) = true)
    (h : strictPair (cell.forms s.indep s.large) i j (rowPoly s.indep s.large cell i.index)
      (rowPoly s.indep s.large cell j.index) = true) :
    0 < evalPoly4 (rowPoly s.indep s.large cell i.index).Z x ∨
    0 < evalPoly4 (neg (rowPoly s.indep s.large cell j.index).Z) x := by
  simp only [strictPair, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (strict_left hx h)
  · exact Or.inr (strict_right hx h (fun ht => (row_domain hx hj ht).1))
  · obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.1.trans_ne one_ne_zero)
    have hp := lt_of_le_of_ne (hx.1 k) (Ne.symm hk)
    rcases Bool.or_eq_true_iff.mp (all4_true h k) with a | a
    · exact Or.inl (evalPoly4_pos_of_purePos hl hx.1 hp a)
    · exact Or.inr (evalPoly4_pos_of_purePos hh hx.1 hp a)
  · exact face_strict_sound (Cell.eval_forms hx) hx.1 hl hh h

/-! ## Checked row pairs and positive mixtures -/

/-- A candidate row and the sign/domain tests needed to use it. -/
structure CheckedRow where
  ok : Bool
  row : PolyRow

def pairPoly (indep large : Bool) (cell : Cell) (p : Pair) : CheckedRow :=
  let f := cell.forms indep large
  let get := fun r : Row => rowPoly indep large cell r.index
  let valid := rowOK large f
  match p with
  | .raw j => ⟨valid j, (get j).scale (3 * D_ext)⟩
  | .atZero j =>
    let v := get j
    ⟨valid j && allNonneg (neg v.Z), v.zeroEnd.scale (3 * D_ext)⟩
  | .atThird i =>
    let u := get i
    ⟨valid i && allNonneg u.Z, u.thirdEnd.scale D_ext⟩
  | .eliminate i j =>
    let u := get i
    let v := get j
    let lo := u.Z
    let hi := neg v.Z
    let result := (u.times hi v.deg).plus (v.times lo u.deg)
    ⟨valid i && valid j && allNonneg lo && allNonneg hi &&
      strictPair f i j u v && isZero result.Z, result.scale 3⟩

theorem pairPoly_pos {s : Game7.FinalClosure.ScalarState} {cell : Cell} {x : Fin 4 → ℝ}
    (hx : cell.represents (pt s) x) (p : Pair)
    (hok : (pairPoly s.indep s.large cell p).ok = true) :
    0 < (pairPoly s.indep s.large cell p).row.eval x s.g s.h s.z := by
  have hD : 0 < ((3 * D_ext : Int) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat]
    exact mul_pos (by norm_num) D_ext_pos
  cases p with
  | raw j =>
    simp only [pairPoly] at hok ⊢
    rw [PolyRow.eval_scale]
    exact mul_pos hD (row_pos hx hok)
  | atZero j =>
    simp only [pairPoly, Bool.and_eq_true] at hok ⊢
    rw [PolyRow.eval_scale, PolyRow.eval_zeroEnd]
    have hz := evalPoly4_nonneg hok.2 hx.1
    rw [evalPoly4_neg, neg_nonneg] at hz
    exact mul_pos hD (Algebra.at_zero (row_pos hx hok.1) hz s.hz_nonneg)
  | atThird i =>
    simp only [pairPoly, Bool.and_eq_true] at hok ⊢
    rw [PolyRow.eval_scale, PolyRow.eval_thirdEnd]
    exact mul_pos D_ext_pos (Algebra.at_third (row_pos hx hok.1)
      (evalPoly4_nonneg hok.2 hx.1) (by linarith [s.hz_le]))
  | eliminate i j =>
    simp only [pairPoly, Bool.and_eq_true] at hok ⊢
    obtain ⟨⟨⟨⟨⟨hi, hj⟩, hlo⟩, hhi⟩, hs⟩, _⟩ := hok
    have hstrict := strictPair_sound hx hj hlo hhi hs
    rw [PolyRow.eval_scale, PolyRow.eval_plus, PolyRow.eval_times, PolyRow.eval_times,
      mul_comm (PolyRow.eval _ _ _ _ _),
      mul_comm (PolyRow.eval _ _ _ _ _)]
    exact mul_pos (by norm_num) (Algebra.strict_elimination (row_pos hx hi) (row_pos hx hj)
      (evalPoly4_nonneg hhi hx.1) (evalPoly4_nonneg hlo hx.1) hstrict.symm)

namespace PolyRow

def raiseBy (N : Poly4) : Nat → PolyRow → PolyRow
  | 0, u => u
  | k + 1, u => raiseBy N k (u.times N 1)

theorem eval_raiseBy (N : Poly4) (k : Nat) (u : PolyRow) (x : Fin 4 → ℝ) (g h z : ℝ) :
    (raiseBy N k u).eval x g h z = u.eval x g h z * evalPoly4 N x ^ k := by
  induction k generalizing u with
  | zero => simp [raiseBy]
  | succ k ih =>
    rw [raiseBy, ih, eval_times, pow_succ]
    ring

def coeffs (u : PolyRow) : Poly4 := u.L ++ u.G ++ u.H ++ u.Z

/-- Divide all four components by one common gcd, preserving the affine row. -/
def primitive (u : PolyRow) : PolyRow :=
  let k : Int := primitiveScale u.coeffs
  ⟨u.deg, divExact u.L k, divExact u.G k, divExact u.H k, divExact u.Z k⟩

theorem eval_primitive (u : PolyRow) (x : Fin 4 → ℝ) (g h z : ℝ) :
    (primitiveScale u.coeffs : ℝ) * u.primitive.eval x g h z = u.eval x g h z := by
  let k := primitiveScale u.coeffs
  have hk : 0 < k := primitiveScale_pos _
  have he (p : Poly4) (hp : ∀ t ∈ p, t ∈ u.coeffs) :
      (k : ℝ) * evalPoly4 (divExact p k) x = evalPoly4 p x := by
    simpa only [Int.cast_natCast] using
      evalPoly4_divExact p k (by omega) (fun t ht => primitiveScale_dvd _ _ (hp t ht)) x
  have hL := he u.L (by intro t ht; simp [coeffs, ht])
  have hG := he u.G (by intro t ht; simp [coeffs, ht])
  have hH := he u.H (by intro t ht; simp [coeffs, ht])
  have hZ := he u.Z (by intro t ht; simp [coeffs, ht])
  simp only [primitive, eval, eval0]
  linear_combination hL + g * hG + h * hH + z * hZ

theorem primitive_pos {u : PolyRow} {x : Fin 4 → ℝ} {g h z : ℝ}
    (hp : 0 < u.eval x g h z) : 0 < u.primitive.eval x g h z := by
  rw [← eval_primitive u x g h z] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end PolyRow

/-- Integer denominator and numerator of 2^q (16+t)/16. Euclidean
division gives 0 ≤ t < 16 even for negative codes. Common factors will
be removed by the subsequent primitive-row normalization. -/
def weights (code : Int) : Int × Int :=
  let q := code / 16
  let t := code % 16
  (16 * 2 ^ (-q).toNat, (16 + t) * 2 ^ q.toNat)

theorem weights_pos (code : Int) : 0 < ((weights code).1 : ℝ) ∧ 0 < ((weights code).2 : ℝ) := by
  have ht : 0 ≤ code % 16 := Int.emod_nonneg _ (by decide)
  have hn : 0 < (weights code).1 ∧ 0 < (weights code).2 := by
    unfold weights
    dsimp only
    constructor <;> positivity
  exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩

theorem weights_ratio (code : Int) :
    ((weights code).2 : ℝ) / (weights code).1 =
      (2 : ℝ) ^ (code / 16) * (16 + ((code % 16 : Int) : ℝ)) / 16 := by
  have hexp (q : Int) : (2 : ℝ) ^ q = 2 ^ q.toNat / 2 ^ (-q).toNat := by
    have he : q = (q.toNat : Int) - ((-q).toNat : Int) := by omega
    conv => lhs; rw [he]
    rw [zpow_natCast_sub_natCast₀ (by norm_num)]
  rw [hexp]
  simp only [weights, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat]
  field_simp

def mixRows (N : Poly4) (u v : PolyRow) (code : Int) : PolyRow :=
  let a := PolyRow.raiseBy N (v.deg - u.deg) u
  let b := PolyRow.raiseBy N (u.deg - v.deg) v
  (a.scale (weights code).1).plus (b.scale (weights code).2)

theorem mixRows_pos {N : Poly4} {u v : PolyRow} {x : Fin 4 → ℝ} {g h z : ℝ}
    (hN : 0 < evalPoly4 N x) (hu : 0 < u.eval x g h z) (hv : 0 < v.eval x g h z)
    (code : Int) : 0 < (mixRows N u v code).eval x g h z := by
  simp only [mixRows, PolyRow.eval_plus, PolyRow.eval_scale, PolyRow.eval_raiseBy]
  obtain ⟨ha, hb⟩ := weights_pos code
  exact add_pos (mul_pos ha (mul_pos hu (pow_pos hN _))) (mul_pos hb (mul_pos hv (pow_pos hN _)))

/-! ## Box, tangent and ellipse tests -/

/-- The ellipse coefficients with B equal to half the negative cross coefficient.
K has degree four, the others have degree two. -/
structure EllipsePoly where
  A : Poly4
  B : Poly4
  E : Poly4
  M : Poly4
  K : Poly4

namespace EllipsePoly

def one (f : Forms) : EllipsePoly :=
  let pr := f.P *ₚ f.R
  let A := 4 •ₚ (f.R *ₚ f.R)
  ⟨A, 2 •ₚ pr, f.P *ₚ (f.P +ₚ f.R), 4 •ₚ pr, A *ₚ pr⟩

def half (f : Forms) : EllipsePoly :=
  let pr := f.P *ₚ f.R
  let rr := f.R *ₚ f.R
  let A := 36 •ₚ rr
  ⟨A, 12 •ₚ pr, 4 •ₚ (f.P *ₚ f.P) +ₚ 8 •ₚ pr, 24 •ₚ pr -ₚ rr, 8 •ₚ (A *ₚ pr)⟩

def check (q : EllipsePoly) (tangent : Bool) (G H t : Poly4) : Bool :=
  let line := q.E *ₚ G -ₚ q.M *ₚ H
  if tangent then allNonneg (neg line)
  else
    -- B-M = F₀-B for M = 2B-F₀.
    let md := q.E *ₚ (q.B -ₚ q.M) *ₚ G -ₚ (q.A *ₚ q.E -ₚ q.B *ₚ q.M) *ₚ H
    let prod := q.K *ₚ t
    allNonneg (2 •ₚ prod -ₚ md) &&
      allNonneg (4 •ₚ ((prod -ₚ md) *ₚ t) -ₚ line *ₚ line)

structure Valid (q : EllipsePoly) (x : Fin 4 → ℝ) (s : Game7.FinalClosure.ScalarState) : Prop where
  Epos : 0 < evalPoly4 q.E x
  Kpos : 0 < evalPoly4 q.K x
  det : evalPoly4 q.K x = Algebra.det (evalPoly4 q.A x) (evalPoly4 q.B x) (evalPoly4 q.E x)
  ellipse : Algebra.ellipse (evalPoly4 q.A x) (evalPoly4 q.B x) (evalPoly4 q.E x)
    (evalPoly4 q.M x) s.g (1 - s.h) ≤ 0

variable {f : Forms} {x : Fin 4 → ℝ} {s : Game7.FinalClosure.ScalarState} {n : ℝ}

private theorem sides_pos (hf : f.Eval s x n) :
    0 < evalPoly4 f.P x ∧ 0 < evalPoly4 f.R x := by
  rw [hf.P, hf.R]
  cases s.indep <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> first | exact mul_pos hf.pos s.ha_pos | exact mul_pos hf.pos s.hb_pos

theorem one_valid (hf : f.Eval s x n) : (one f).Valid x s := by
  obtain ⟨hp, hr⟩ := sides_pos hf
  constructor <;>
    simp only [one, evalPoly4_add, evalPoly4_mul, evalPoly4_scale, Int.cast_ofNat]
  · positivity
  · positivity
  · unfold Algebra.det
    ring
  · rw [hf.P, hf.R]
    refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg n) s.hellipse1)
    unfold Algebra.ellipse Algebra.quad ellipseQ1
    ring

theorem half_valid (hf : f.Eval s x n) : (half f).Valid x s := by
  obtain ⟨hp, hr⟩ := sides_pos hf
  constructor <;>
    simp only [half, evalPoly4_add, evalPoly4_sub, evalPoly4_mul, evalPoly4_scale, Int.cast_ofNat]
  · positivity
  · positivity
  · unfold Algebra.det
    ring
  · rw [hf.P, hf.R]
    refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg n) s.hellipseHalf)
    unfold Algebra.ellipse Algebra.quad ellipseQHalf
    ring

theorem check_sound {q : EllipsePoly} (hv : q.Valid x s) (hx : ∀ i, 0 ≤ x i)
    {G H t : Poly4} (hH : 0 ≤ evalPoly4 H x) (ht : 0 ≤ evalPoly4 t x) {tangent : Bool}
    (hc : q.check tangent G H t = true) :
    evalPoly4 G x * s.g - evalPoly4 H x * (1 - s.h) ≤ evalPoly4 t x := by
  have hK := hv.Kpos
  rw [hv.det] at hK
  unfold check at hc
  dsimp only at hc
  split at hc
  · have hl := evalPoly4_nonneg hc hx
    rw [evalPoly4_neg, neg_nonneg, evalPoly4_sub, evalPoly4_mul, evalPoly4_mul] at hl
    exact le_trans (Algebra.tangent_support hv.Epos hK s.hg_nonneg hH hv.ellipse hl) ht
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    have hs := evalPoly4_nonneg h1 hx
    have hd := evalPoly4_nonneg h2 hx
    simp only [evalPoly4_sub, evalPoly4_mul, evalPoly4_scale, Int.cast_ofNat, hv.det] at hs hd
    apply Algebra.ellipse_support hv.Epos hK hv.ellipse
    · unfold Algebra.axis Algebra.md
      linarith only [hs]
    · unfold Algebra.disc Algebra.md Algebra.line
      linarith only [hd]

end EllipsePoly

def PolyRow.corner (u : PolyRow) : Poly4 := neg u.L -ₚ u.H

def supportPoly (f : Forms) (method : Method) (u : PolyRow) : Bool :=
  let t := u.corner
  allNonneg u.G && allNonneg u.H && allNonneg t &&
    match method with
    | .box => allNonneg (4 •ₚ t -ₚ u.G)
    | .tangentOne => (EllipsePoly.one f).check true u.G u.H t
    | .ellipseOne => (EllipsePoly.one f).check false u.G u.H t
    | .tangentHalf => (EllipsePoly.half f).check true u.G u.H t
    | .ellipseHalf => (EllipsePoly.half f).check false u.G u.H t

/-- The checked G and H signs give the lower endpoint. The selected
box, tangent, or discriminant inequality gives the upper endpoint. -/
theorem supportPoly_sound {f : Forms} {x : Fin 4 → ℝ} {s : Game7.FinalClosure.ScalarState} {n : ℝ}
    (hf : f.Eval s x n) (hx : ∀ i, 0 ≤ x i) {method : Method} {u : PolyRow}
    (hok : supportPoly f method u = true) :
    evalPoly4 u.L x ≤ u.eval0 x s.g s.h ∧ u.eval0 x s.g s.h ≤ 0 := by
  simp only [supportPoly, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hG, hH⟩, ht⟩, hc⟩ := hok
  have g := evalPoly4_nonneg hG hx
  have h := evalPoly4_nonneg hH hx
  have t := evalPoly4_nonneg ht hx
  constructor
  · unfold PolyRow.eval0
    exact le_trans (le_add_of_nonneg_right (mul_nonneg g s.hg_nonneg))
      (le_add_of_nonneg_right (mul_nonneg h s.hh_nonneg))
  have hw : evalPoly4 u.G x * s.g - evalPoly4 u.H x * (1 - s.h) ≤ evalPoly4 u.corner x := by
    cases method with
    | box =>
      have hb := evalPoly4_nonneg hc hx
      rw [evalPoly4_sub, evalPoly4_scale, Int.cast_ofNat, sub_nonneg] at hb
      exact Algebra.box_support (by linarith [s.hg_le]) (sub_nonneg.mpr s.hh_le) g h hb
    | tangentOne => exact EllipsePoly.check_sound (EllipsePoly.one_valid hf) hx h t hc
    | ellipseOne => exact EllipsePoly.check_sound (EllipsePoly.one_valid hf) hx h t hc
    | tangentHalf => exact EllipsePoly.check_sound (EllipsePoly.half_valid hf) hx h t hc
    | ellipseHalf => exact EllipsePoly.check_sound (EllipsePoly.half_valid hf) hx h t hc
  rw [PolyRow.corner, evalPoly4_sub, evalPoly4_neg] at hw
  unfold PolyRow.eval0
  linarith only [hw]

/-! ## Ordinary leaves and interpolation -/

def Pair.isRaw : Pair → Bool
  | .raw _ => true
  | .atZero _ | .atThird _ | .eliminate _ _ => false

/-- A nonzero z coefficient requires a raw input and both endpoint tests. -/
def checkEndpoints (f : Forms) (method : Method) (raw : Bool) (v : PolyRow) : Bool :=
  let u := v.primitive
  decide (0 < polyGcd v.coeffs) &&
    supportPoly f method u && (isZero u.Z || (raw && supportPoly f method u.thirdEnd))

theorem checkEndpoints_sound {f : Forms} {x : Fin 4 → ℝ} {s : Game7.FinalClosure.ScalarState} {n : ℝ}
    (hf : f.Eval s x n) (hx : ∀ i, 0 ≤ x i) {method : Method} {v : PolyRow} {raw : Bool}
    (hp : 0 < v.eval x s.g s.h s.z) (hc : checkEndpoints f method raw v = true) : False := by
  simp only [checkEndpoints, Bool.and_eq_true, Bool.or_eq_true] at hc
  have h0 := (supportPoly_sound hf hx hc.1.2).2
  have h1 : 3 * v.primitive.eval0 x s.g s.h + evalPoly4 v.primitive.Z x ≤ 0 := by
    rcases hc.2 with hz | ht
    · rw [evalPoly4_eq_zero hz]
      linarith only [h0]
    · rw [← PolyRow.eval0_thirdEnd]
      exact (supportPoly_sound hf hx ht.2).2
  have h := Algebra.interval_endpoints s.hz_nonneg (by linarith [s.hz_le]) h0 h1
  exact (not_lt_of_ge h) (PolyRow.primitive_pos hp)

def checkOrdinary (indep large : Bool) (cell : Cell) (r : Rule) : Bool :=
  let f := cell.forms indep large
  match r with
  | .single method p =>
    let a := pairPoly indep large cell p
    a.ok && checkEndpoints f method p.isRaw a.row
  | .mix method p q code =>
    let a := pairPoly indep large cell p
    let b := pairPoly indep large cell q
    a.ok && b.ok && checkEndpoints f method (p.isRaw || q.isRaw) (mixRows f.N a.row b.row code)

theorem checkOrdinary_sound (s : Game7.FinalClosure.ScalarState) (cell : Cell) (r : Rule)
    (hc : cell.covers (pt s)) (hh : checkOrdinary s.indep s.large cell r = true) : False := by
  obtain ⟨x, hx⟩ := hc
  have hf := Cell.eval_forms hx
  cases r with
  | single method p =>
    simp only [checkOrdinary, Bool.and_eq_true] at hh
    exact checkEndpoints_sound hf hx.1 (pairPoly_pos hx p hh.1) hh.2
  | mix method p q code =>
    simp only [checkOrdinary, Bool.and_eq_true] at hh
    have hn : 0 < evalPoly4 (cell.forms s.indep s.large).N x := by rw [hf.N]; exact hf.pos
    exact checkEndpoints_sound hf hx.1
      (mixRows_pos hn (pairPoly_pos hx p hh.1.1) (pairPoly_pos hx q hh.1.2) code) hh.2

/-! ## Vertex checks for the contact box -/

/-- Exact integer check of |v/(2s) - num/den| ≤ 1/512. -/
def inRadius (v : Int) (s : Nat) (r : Ratio) : Bool :=
  let scale := 2 * (s : Int)
  let d := (r.den : Int) * scale
  let gap := 512 * ((r.den : Int) * v - (r.num : Int) * scale)
  decide (-d ≤ gap ∧ gap ≤ d)

def checkContact (cell : Cell) (large : Bool := true) : Bool :=
  large && all4 fun j =>
    inRadius (cell.v j 0) cell.scale boxB &&
    inRadius (cell.v j 1 + cell.v j 2) cell.scale boxC &&
    inRadius (cell.v j 2) cell.scale boxE

private theorem weighted_bounds {x v : Fin 4 → ℝ} {l u : ℝ} (hx : ∀ j, 0 ≤ x j)
    (hs : ∑ j, x j = 1) (hv : ∀ j, l ≤ v j ∧ v j ≤ u) :
    l ≤ ∑ j, v j * x j ∧ ∑ j, v j * x j ≤ u := by
  constructor
  · calc
      l = ∑ j, l * x j := by rw [← Finset.mul_sum, hs, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv j).1 (hx j)
  · calc
      _ ≤ ∑ j, u * x j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv j).2 (hx j)
      _ = u := by rw [← Finset.mul_sum, hs, mul_one]

private theorem inRadius_sound {x : Fin 4 → ℝ} {v : Fin 4 → Int} {s : Nat} {q : ℝ} {r : Ratio}
    (hs : 0 < s) (hx : ∀ j, 0 ≤ x j) (hsum : ∑ j, x j = 1)
    (heq : ∑ j, (v j : ℝ) * x j = 2 * (s : ℝ) * q)
    (hv : ∀ j, inRadius (v j) s r = true) :
    Contact.Bounded (q - (r.num : ℝ) / r.den) (1 / 512) := by
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have h (j : Fin 4) :
      -(r.den : ℝ) * (2 * s) ≤
        512 * ((r.den : ℝ) * v j - r.num * (2 * (s : ℝ))) ∧
      512 * ((r.den : ℝ) * v j - r.num * (2 * (s : ℝ))) ≤ (r.den : ℝ) * (2 * s) := by
    have hh := hv j
    simp only [inRadius, decide_eq_true_eq] at hh
    rw [neg_mul]
    exact_mod_cast hh
  have h' := weighted_bounds hx hsum h
  simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, heq] at h'
  unfold Contact.Bounded
  constructor <;> field_simp <;> apply le_of_mul_le_mul_left _ hs' <;> linarith only [h'.1, h'.2]

theorem contact_bounds {s : Game7.FinalClosure.ScalarState} {cell : Cell} (hl : s.large = true)
    (hc : cell.covers (pt s)) (hh : checkContact cell = true) :
    Contact.Bounded (s.b - 3949 / 20000) (1 / 512) ∧
    Contact.Bounded (s.c - 2773 / 10000) (1 / 512) ∧
    Contact.Bounded (s.e - 109 / 2500) (1 / 512) := by
  obtain ⟨x, hx, hsum, hp⟩ := hc
  have hd : (cell.scale : ℝ) ≠ 0 := by exact_mod_cast cell.scale_pos.ne'
  have hb := (eq_div_iff hd).mp (hp 0)
  have hy := (eq_div_iff hd).mp (hp 1)
  have he := (eq_div_iff hd).mp (hp 2)
  simp [pt, hl] at hb hy he
  have hv := all4_true (Bool.and_eq_true_iff.mp hh).2
  simp only [Bool.and_eq_true] at hv
  have hb' := inRadius_sound (q := s.b) cell.scale_pos hx hsum
    (v := fun j => cell.v j 0) (by rw [← hb]; ring) (fun j => (hv j).1.1)
  have hc' := inRadius_sound (q := s.c) cell.scale_pos hx hsum
    (v := fun j => cell.v j 1 + cell.v j 2) (by
      simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [← hy, ← he, s.he_eq]
      ring) (fun j => (hv j).1.2)
  have he' := inRadius_sound (q := s.e) cell.scale_pos hx hsum
    (v := fun j => cell.v j 2) (by rw [← he]; ring) (fun j => (hv j).2)
  norm_num [boxB, boxC, boxE] at hb' hc' he'
  exact ⟨hb', hc', he'⟩

namespace ContactBridge
open Contact

noncomputable def U (b : ℝ) : ℝ :=
  (b - 197451142513243723345465815369645610898070 / 10 ^ 42) / 4
noncomputable def V (c : ℝ) : ℝ :=
  (c - 277298619953544423880886836360507026641929 / 10 ^ 42) / 4
noncomputable def W (b c e : ℝ) : ℝ :=
  e - 43599284052849735253003508996913001108163 / 10 ^ 42 + U b - V c

theorem u_bound {b : ℝ} (hb : Bounded (b - 3949 / 20000) (1 / 512)) :
    Bounded (2000 * U b) 1 := by
  unfold Bounded U at *
  constructor <;> linarith

theorem v_bound {c : ℝ} (hc : Bounded (c - 2773 / 10000) (1 / 512)) :
    Bounded (2000 * V c) 1 := by
  unfold Bounded V at *
  constructor <;> linarith

theorem w_bound {b c e : ℝ} (hu : Bounded (2000 * U b) 1) (hv : Bounded (2000 * V c) 1)
    (he : Bounded (e - 109 / 2500) (1 / 512)) :
    Bounded (2000 * W b c e) 6 := by
  unfold Bounded W at *
  constructor <;> linarith

theorem b_eq (b : ℝ) : bCoord (U b) = scale * b := by
  unfold bCoord U scale
  ring

theorem c_eq (c : ℝ) : cCoord (V c) = scale * c := by
  unfold cCoord V scale
  ring

theorem e_eq (b c e : ℝ) : eCoord (U b) (V c) (W b c e) = scale * e := by
  unfold eCoord W scale
  ring

end ContactBridge

/-! ## The three active rows at the certified threshold -/

namespace ContactBridge
open Contact

theorem scale_half : (halfScale : ℝ) = scale / 2 := by
  norm_num [halfScale, scale]

theorem scale_cost : (costScaled : ℝ) = scale ^ 2 * Game7.FinalClosure.C_cert := by
  norm_num [costScaled, scale, Game7.FinalClosure.C_cert, C_cert_rat]

theorem theta_eq (s : Game7.FinalClosure.ScalarState) :
    thetaOne s.indep (scale * s.b) (scale * s.c) s.g (1 - s.h) =
    (scale : ℝ) ^ 2 * ellipseQ1 (if s.indep then s.a else s.b)
      (if s.indep then s.b else s.a) s.g (1 - s.h) := by
  have ha : s.a = 1 - s.b - s.c := by linarith [s.hsum_abc]
  rw [ha]
  cases s.indep <;> simp [thetaOne, ellipseQ1, pSide, rSide, sideA] <;> ring

set_option maxHeartbeats 900000 in
theorem row3_eq (s : Game7.FinalClosure.ScalarState) :
    scaled3 s.indep (scale * s.b) (scale * s.c) (scale * s.e) s.g (1 - s.h) s.z =
    4 * (scale : ℝ) ^ 3 *
      rowVal s.indep Game7.FinalClosure.C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z 3 := by
  have ha : s.a = 1 - s.b - s.c := by linarith [s.hsum_abc]
  rw [s.he_eq, ha]
  cases s.indep <;>
    norm_num [rowVal, baseRowVal, rowL, rowU, chi, scaled3, fThree, gThree, zThree,
      cutLeft, cutRight, cutN, cutM, sideA, scale_cost, scale_half] <;> ring

set_option maxHeartbeats 900000 in
theorem row4_eq (s : Game7.FinalClosure.ScalarState) (hl : s.large = true) :
    scaled4 s.indep (scale * s.b) (scale * s.c) (scale * s.e) s.g (1 - s.h) s.z =
    8 * (scale : ℝ) ^ 4 *
      rowVal s.indep Game7.FinalClosure.C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z 4 := by
  have ha : s.a = 1 - s.b - s.c := by linarith [s.hsum_abc]
  have hy0 : s.y0 = 0 := by simp [s.hy0_eq, hl]
  rw [s.he_eq, ha, hy0]
  cases s.indep <;>
    norm_num [rowVal, baseRowVal, rowL, rowU, chi, scaled4, fFour, gFour, zFour,
      cutLeft, cutInitial, cutN0, cutM, sideA, scale_cost, scale_half] <;> ring

theorem row13_eq (s : Game7.FinalClosure.ScalarState) :
    scaled13 s.indep (scale * s.b) (scale * s.c) (scale * s.e) s.g (1 - s.h) s.z =
    12 * (scale : ℝ) ^ 3 *
      rowVal s.indep Game7.FinalClosure.C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z 13 := by
  have h := row3_eq s
  rw [s.he_eq] at h ⊢
  norm_num [rowVal, rowKappa, scaled3, scaled13, zThirteen] at h ⊢
  linear_combination 3 * h

theorem active (s : Game7.FinalClosure.ScalarState) (hl : s.large = true) (hc : s.c ≤ 1 / 3) :
    Active s.indep (scale * s.b) (scale * s.c) (scale * s.e) s.g (1 - s.h) s.z := by
  have hS : 0 < (scale : ℝ) := scale_pos
  have h3 := s.hrows 3 (by decide) (by decide) (by decide) (fun _ => by decide) (by omega)
  have h4 := s.hrows 4 (by decide) (by decide) (by decide) (fun _ => by decide) (by omega)
  have h13 := s.hrows 13 (by decide) (by decide) (by decide) (fun _ => by decide) (fun _ => hc)
  unfold Active
  rw [theta_eq s, row3_eq s, row4_eq s hl, row13_eq s]
  exact ⟨s.hg_nonneg, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) s.hellipse1,
    mul_pos (by positivity) h3, mul_pos (by positivity) h4, mul_pos (by positivity) h13⟩

end ContactBridge

open ContactBridge in
theorem checkContact_sound (s : Game7.FinalClosure.ScalarState) (cell : Cell)
    (hl : s.large = true) (hc : cell.covers (pt s)) (hh : checkContact cell = true) : False := by
  obtain ⟨hb, hct, he⟩ := contact_bounds hl hc hh
  have hu := u_bound hb
  have hv := v_bound hct
  have hw := w_bound hu hv he
  have hthird : s.c ≤ 1 / 3 := by linarith only [hct.2]
  have h := Contact.no_active_point s.indep s.g (1 - s.h) s.z hu hv hw
  rw [b_eq, c_eq, e_eq] at h
  exact h (active s hl hthird)

/-! ## Tree induction -/

def checkTree (indep large : Bool) (cell : Cell) {n : Nat} (t : Tree true n) : Bool :=
  Tree.check (checkOrdinary indep large) (fun c => checkContact c large) Cell.divide t cell

/-- Every accepted tree excludes exactly the scalar states in the indicated
regime whose normalized point lies in its starting cell. -/
theorem checkTree_sound (s : FinalClosure.ScalarState) {n : Nat} (t : Tree true n)
    (cell : Cell) (hcheck : checkTree s.indep s.large cell t = true)
    (hcover : cell.covers (pt s)) : False := by
  refine Tree.sound (checkOrdinary s.indep s.large) (fun c => checkContact c s.large)
    Cell.divide (fun c => c.covers (pt s) → False) ?_ ?_ ?_ t cell hcheck hcover
  · exact fun c r hr hc => checkOrdinary_sound s c r hc hr
  · intro _ c h hc
    have hl : s.large = true := (Bool.and_eq_true_iff.mp h).1
    rw [hl] at h
    exact checkContact_sound s c hl hc h
  · intro c edge left right hc
    exact (Cell.divide_covers edge hc).elim left right

theorem forest_sound {indep large : Bool} {n : Nat} (t : Tree true n)
    (hcheck : checkTree indep large rootCell t = true) :
    ∀ s : FinalClosure.ScalarState, s.indep = indep → s.large = large → False := by
  intro s hi hl
  subst indep large
  exact checkTree_sound s t rootCell hcheck (rootCell_covers s)


end Game7.Round5

-- ==================== GraphToScalar.lean ====================

/-!
# From a failing fractional bisection to the scalar certificate domain

All profiles are on the original vertex type. Restriction sets the other
coordinates to zero, so a maximum over the support, degree estimates, and
weighted double counts also apply when some of the original weights vanish.
-/

namespace Game7.FinalClosure

open Game7.Round3
open Game7.Round5 hiding ScalarState C_cert C_cert_lower
open scoped Classical

noncomputable section
namespace Reduction

variable {n : ℕ}

local notation "mass" => scalarMass
local notation "deg" => weightedDegree

/-- The failure hypothesis, with both parts of the bisection in the original units. -/
private def Fails (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) → 2 * (∑ i, x i) = 1 →
    C_cert < max (edgeSum G x) (edgeSum G (fun i => w i - x i))

private lemma threshold : (1 : ℝ) / 16 < C_cert := C_ext_lower.trans C_ext_lt_C_cert

/-! ## Weighted sums and the symmetric edge form -/

private lemma mass_add (x y : Fin n → ℝ) : mass (x + y) = mass x + mass y := by
  simp only [scalarMass, Pi.add_apply, Finset.sum_add_distrib]

private lemma mass_scale (a : ℝ) (x : Fin n → ℝ) : mass (a • x) = a * mass x := by
  simp only [scalarMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma restrict_le {x : Fin n → ℝ} (hx : 0 ≤ x) (S : Set (Fin n)) :
    restrictTo S x ≤ x := by
  intro i
  change (if i ∈ S then x i else 0) ≤ x i
  split
  · exact le_rfl
  · exact hx i

private lemma deg_add (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) (i : Fin n) :
    deg G (x + y) i = deg G x i + deg G y i := by
  unfold weightedDegree
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j <;> simp [h]

private lemma mass_neighbors (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    mass (restrictTo (G.neighborSet i) x) = deg G x i := by
  simp only [scalarMass, restrictTo, SimpleGraph.mem_neighborSet, weightedDegree]

/-- The directed edge sum with potentially different weights on the two ends. -/
private def mix (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * deg G y i

private lemma mix_eq (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    mix G x y = ∑ i, ∑ j, if G.Adj i j then x i * y j else 0 := by
  simp only [mix, weightedDegree, Finset.mul_sum, mul_ite, mul_zero]

private lemma mix_symm (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    mix G x y = mix G y x := by
  rw [mix_eq, mix_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.adj_comm j i, mul_comm]

private lemma mix_add (G : SimpleGraph (Fin n)) (x y z : Fin n → ℝ) :
    mix G (x + y) z = mix G x z + mix G y z := by
  simp only [mix, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma mix_add_right (G : SimpleGraph (Fin n)) (x y z : Fin n → ℝ) :
    mix G x (y + z) = mix G x y + mix G x z := by
  simp only [mix, deg_add, mul_add, Finset.sum_add_distrib]

private lemma mix_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x y : Fin n → ℝ) :
    mix G (a • x) y = a * mix G x y := by
  simp only [mix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma mix_scale_right (G : SimpleGraph (Fin n)) (a : ℝ) (x y : Fin n → ℝ) :
    mix G x (a • y) = a * mix G x y := by
  rw [mix_symm, mix_scale, mix_symm G y]

private lemma mix_self (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    mix G x x = 2 * edgeSum G x := by
  have h := degree_sum_y_identity G x 0 x (zero_add x).symm
  change mix G x x = mix G x 0 + 2 * edgeSum G x at h
  have hz : mix G x 0 = 0 := by simp [mix, weightedDegree]
  rwa [hz, zero_add] at h

private lemma cost_add (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    edgeSum G (x + y) = edgeSum G x + edgeSum G y + mix G x y := by
  have h := mix_self G (x + y)
  rw [mix_add, mix_add_right, mix_add_right, mix_self, mix_self, mix_symm G y] at h
  linarith only [h]

private lemma cost_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x : Fin n → ℝ) :
    edgeSum G (a • x) = a ^ 2 * edgeSum G x := by
  have h := mix_self G (a • x)
  rw [mix_scale, mix_scale_right, mix_self] at h
  linarith only [h]

private lemma mix_bounds (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mix G x y ∧ mix G x y ≤ mass x * mass y := by
  rw [mix_eq, scalarMass, scalarMass, Finset.sum_mul]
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

private lemma sum_bound {u f : Fin n → ℝ} {t : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, u i ≠ 0 → f i ≤ t) : (∑ i, u i * f i) ≤ mass u * t := by
  rw [scalarMass, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : u i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (h i hi) (hu i)

private lemma mantel (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} {S : Set (Fin n)}
    (hx : 0 ≤ x) (hs : Function.support x ⊆ S) (hf : G.CliqueFreeOn S 3) :
    edgeSum G x ≤ mass x ^ 2 / 4 := by
  have he : restrictTo S x = x := by
    funext i
    by_cases hi : x i = 0
    · simp [restrictTo, hi]
    · simp [restrictTo, hs hi]
  simpa only [he] using weighted_mantel_on_set G S x hx hf

/-- Weighted Cauchy in a form that keeps all later moment calculations polynomial. -/
private lemma moment_bound {x : Fin n → ℝ} (hx : 0 ≤ x) (hm : 0 < mass x)
    (f : Fin n → ℝ) :
    (∑ i, x i * f i) ^ 2 ≤ mass x * ∑ i, x i * f i ^ 2 := by
  let m := mass x
  let t := ∑ i, x i * f i
  have h : 0 ≤ ∑ i, (m ^ 2 * (x i * f i ^ 2) - (2 * m * t) * (x i * f i) +
      x i * t ^ 2) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h0 := mul_nonneg (hx i) (sq_nonneg (m * f i - t))
    linarith only [h0]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul] at h
  change 0 ≤ m ^ 2 * (∑ i, x i * f i ^ 2) - 2 * m * t * t + m * t ^ 2 at h
  change t ^ 2 ≤ m * ∑ i, x i * f i ^ 2
  apply le_of_mul_le_mul_left _ (show 0 < m from hm)
  linarith only [h]

private lemma dense {G : SimpleGraph (Fin n)} {w : Fin n → ℝ} (hw : 0 ≤ w)
    (hsum : mass w = 1) (hf : Fails G w) : 4 * C_cert < edgeSum G w := by
  let x := (1 / 2 : ℝ) • w
  have hx (i : Fin n) : 0 ≤ x i ∧ x i ≤ w i := by
    change 0 ≤ 1 / 2 * w i ∧ 1 / 2 * w i ≤ w i
    constructor <;> linarith only [show 0 ≤ w i from hw i]
  have hxsum : 2 * mass x = 1 := by rw [mass_scale, hsum]; norm_num
  have eq : (fun i => w i - x i) = x := by
    funext i
    change w i - 1 / 2 * w i = 1 / 2 * w i
    ring
  have hb := hf x hx hxsum
  rw [eq, max_self, cost_scale] at hb
  linarith only [hb]

/-! ## The maximum-degree split -/

private structure First (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (X : Set (Fin n)) (x y : Fin n → ℝ) (z δ : ℝ) : Prop where
  hx : 0 ≤ x
  hy : 0 ≤ y
  split : w = x + y
  total : mass x + mass y = 1
  support : Function.support x ⊆ X
  free : G.CliqueFreeOn X 3
  small : mass y < 1 / 2
  pos : 0 < mass y
  maxDeg : ∀ i, y i ≠ 0 → deg G w i ≤ mass x
  eta : 0 ≤ mass x ^ 2 / 4 - edgeSum G x
  inside : 0 < edgeSum G x
  outside : edgeSum G y = mass y ^ 2 * z
  zBox : 0 ≤ z ∧ z ≤ 1 / 3
  deficit : mass y * δ = mass x * mass y - mix G y w
  nonneg : 0 ≤ δ
  cost : edgeSum G w = mass x * mass y + edgeSum G x - mass y ^ 2 * z - mass y * δ

private lemma first_split {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {w : Fin n → ℝ} (hw : 0 ≤ w) (hsum : mass w = 1) (hp : 4 * C_cert < edgeSum G w) :
    ∃ X x y z δ, First G w X x y z δ := by
  let S := Finset.univ.filter fun i => 0 < w i
  have hS (i : Fin n) : i ∈ S ↔ 0 < w i := by simp [S]
  have hn : S.Nonempty := by
    by_contra h
    have hzero : mass w = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm (le_of_not_gt fun hpos => h ⟨i, (hS i).mpr hpos⟩) (hw i)
    linarith only [hsum, hzero]
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image (deg G w) hn
  let X := G.neighborSet v
  let x := restrictTo X w
  let y := restrictTo Xᶜ w
  let c := mass y
  let d := mass x
  have hwv := (hS v).mp hv
  have hvd : d = deg G w v := mass_neighbors G w v
  have hx : 0 ≤ x := restrictTo_nonneg hw
  have hy : 0 ≤ y := restrictTo_nonneg hw
  have hxy : w = x + y := (restrictTo_complement_add X w).symm
  have hsum' : d + c = 1 := (mass_add x y).symm.trans ((congrArg scalarMass hxy.symm).trans hsum)
  have hc : 0 < c := by
    have hev : y v = w v := by simp [y, X, restrictTo]
    exact (hwv.trans_eq hev.symm).trans_le (Finset.single_le_sum (f := y)
      (fun i _ => hy i) (Finset.mem_univ v))
  have hdom {u : Fin n → ℝ} (hu : 0 ≤ u) (hle : u ≤ w) (i : Fin n) (hi : u i ≠ 0) :
      deg G w i ≤ d := by
    have hpos := (lt_of_le_of_ne (show 0 ≤ u i from hu i) (Ne.symm hi)).trans_le (hle i)
    exact (hmax i ((hS i).mpr hpos)).trans_eq hvd.symm
  have hbound {u : Fin n → ℝ} (hu : 0 ≤ u) (hle : u ≤ w) : mix G u w ≤ d * mass u := by
    rw [mul_comm d]
    exact sum_bound (f := deg G w) hu (hdom hu hle)
  have hdeg := hbound hw le_rfl
  rw [mix_self, hsum, mul_one] at hdeg
  have hsmall : c < 1 / 2 := by linarith only [hdeg, hp, threshold, hsum']
  have hfree : G.CliqueFreeOn X 3 := neighborhood_triangle_free G hG
  have hsub := support_restrictTo_subset X w
  let η := d ^ 2 / 4 - edgeSum G x
  have hη : 0 ≤ η := mantel_eta_nonneg (mantel G hx hsub hfree)
  let z := edgeSum G y / c ^ 2
  have hz : 0 ≤ z ∧ z ≤ 1 / 3 := turan_z_bounds hc (edgeSum_nonneg G hy)
    (cover_weighted_turan_support G hy (hG.cliqueFreeOn G))
  have hey : edgeSum G y = c ^ 2 * z := (mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')).symm
  let δ := (d * c - mix G y w) / c
  have hle : y ≤ w := restrict_le hw _
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (hbound hy hle)) hc.le
  have hdef : c * δ = d * c - mix G y w := mul_div_cancel₀ _ hc.ne'
  have he : edgeSum G w = d * c + edgeSum G x - c ^ 2 * z - c * δ := by
    rw [hdef, hxy, cost_add, mix_add_right, mix_self, mix_symm G y x, hey]
    ring
  have hdc : d * c ≤ 1 / 4 := by
    rw [show d = 1 - c by linarith only [hsum']]
    linarith only [sq_nonneg (c - 1 / 2)]
  have hrep : edgeSum G w = d * c + d ^ 2 / 4 - η - c ^ 2 * z - c * δ := by
    unfold η
    linarith only [he]
  have hpos : 0 < edgeSum G x := neighborhood_edge_positive C_cert_lower hp hc.le hdc
    hz.1 hδ hrep (by unfold η; ring)
  exact ⟨X, x, y, z, δ, hx, hy, hxy, hsum', hsub, hfree, hsmall, hc, hdom hy hle,
    hη, hpos, hey, hz, hdef, hδ, he⟩

/-! ## Degree moments on directed edges

The same double count gives an upper bound on a triangle-free part and a
lower bound on the common-neighbor count on the exterior.
-/

private def pairs (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (F : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then x i * x j * F i j else 0

private lemma pairs_mono (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x)
    {F H : Fin n → Fin n → ℝ}
    (hle : ∀ i j, x i ≠ 0 → x j ≠ 0 → G.Adj i j → F i j ≤ H i j) :
    pairs G x F ≤ pairs G x H := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : x i = 0
  · simp [hi]
  by_cases hj : x j = 0
  · simp [hj]
  split
  · exact mul_le_mul_of_nonneg_left (hle i j hi hj ‹_›) (mul_nonneg (hx i) (hx j))
  · exact le_rfl

private lemma pairs_add (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (F H : Fin n → Fin n → ℝ) :
    pairs G x (fun i j => F i j + H i j) = pairs G x F + pairs G x H := by
  simp only [pairs, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j <;> simp [hij]

private lemma pairs_const (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (a : ℝ) :
    pairs G x (fun _ _ => a) = 2 * edgeSum G x * a := by
  rw [← mix_self, mix_eq]
  simp only [pairs, Finset.sum_mul, ite_mul, zero_mul]

private lemma pairs_degrees (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    pairs G x (fun i j => deg G x i + deg G x j) = 2 * ∑ i, x i * deg G x i ^ 2 := by
  have hswap : pairs G x (fun _ j => deg G x j) = pairs G x (fun i _ => deg G x i) := by
    unfold pairs
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.adj_comm j i, mul_comm (x j)]
  rw [pairs_add, hswap, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, ← mul_assoc]
  conv_rhs =>
    lhs
    rw [weightedDegree, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j <;> simp [hij]

private lemma no_triangle {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    (hfree : G.CliqueFreeOn S 3) {i j k : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : G.Adj i j) (hik : G.Adj i k) (hjk : G.Adj j k) : False :=
  G.cliqueFreeOn_two.mp (hfree.of_succ G hi) ⟨hj, hij⟩ ⟨hk, hik⟩ hjk.ne hjk

private lemma triangle_free_moment (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) (hfree : G.CliqueFreeOn (Function.support x) 3) :
    (∑ i, x i * deg G x i ^ 2) ≤ mass x * edgeSum G x := by
  have h : pairs G x (fun i j => deg G x i + deg G x j) ≤ pairs G x (fun _ _ => mass x) := by
    refine pairs_mono G hx ?_
    intro i j hi hj hij
    unfold weightedDegree scalarMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : x k = 0
    · simp [hk]
    by_cases hik : G.Adj i k
    · have hjk : ¬ G.Adj j k := no_triangle hfree hi hj hk hij hik
      simp [hik, hjk]
    by_cases hjk : G.Adj j k <;> simp [hik, hjk, show 0 ≤ x k from hx k]
  rw [pairs_degrees, pairs_const] at h
  linarith only [h]

private def common (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  deg G (restrictTo (G.neighborSet i) x) j

private lemma common_lower (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x)
    (i j : Fin n) : deg G x i + deg G x j ≤ mass x + common G x i j := by
  unfold common weightedDegree scalarMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;>
    simp [restrictTo, hi, hj, show 0 ≤ x k from hx k]

/-- Sum the common-neighbor lower bound over directed edges, then apply
weighted Cauchy to the first degree moment, which equals twice the edge mass. -/
private lemma triangle_lower (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x)
    {c z : ℝ} (hc : 0 < c) (hm : mass x = c) (he : edgeSum G x = c ^ 2 * z) :
    2 * c ^ 3 * z * (4 * z - 1) ≤ pairs G x (common G x) := by
  have h : pairs G x (fun i j => deg G x i + deg G x j) ≤
      pairs G x (fun i j => mass x + common G x i j) :=
    pairs_mono G hx (fun i j _ _ _ => common_lower G hx i j)
  rw [pairs_degrees, pairs_add, pairs_const, hm, he] at h
  have hcs := moment_bound hx (hc.trans_eq hm.symm) (deg G x)
  change mix G x x ^ 2 ≤ mass x * ∑ i, x i * deg G x i ^ 2 at hcs
  rw [mix_self, hm, he] at hcs
  apply le_of_mul_le_mul_left _ hc
  linarith only [hcs, mul_le_mul_of_nonneg_left h hc.le]

/-! ## Ordered triangles and the exterior deficit -/

/-- The profile is already zero off the exterior. Each undirected triangle
appears with all six orderings. -/
private def triWeight (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  if G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then x i * x j * x k else 0

private def triples (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (F : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, triWeight G x i j k * F i j k

private lemma triples_const (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (a : ℝ) :
    triples G x (fun _ _ _ => a) = pairs G x (common G x) * a := by
  unfold triples pairs
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j
  · simp only [hij, ite_true, common, weightedDegree, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;>
      simp [triWeight, restrictTo, hij, hik, hjk]
  · simp [triWeight, hij]

private lemma triples_first (G : SimpleGraph (Fin n)) (x f : Fin n → ℝ) :
    triples G x (fun i _ _ => f i) =
      ∑ i, x i * f i * (2 * edgeSum G (restrictTo (G.neighborSet i) x)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mix_self, mix_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hij : G.Adj i j <;> by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;>
    simp [triWeight, restrictTo, hij, hik, hjk]
  ring

private lemma triples_vertex_sum (G : SimpleGraph (Fin n)) (x f : Fin n → ℝ) :
    triples G x (fun i j k => f i + f j + f k) = 3 * triples G x (fun i _ _ => f i) := by
  have h₂ : triples G x (fun _ j _ => f j) = triples G x (fun i _ _ => f i) := by
    unfold triples
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    unfold triWeight
    rw [G.adj_comm j i, mul_comm (x j)]
    simp only [and_comm]
  have h₃ : triples G x (fun _ _ k => f k) = triples G x (fun _ j _ => f j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold triWeight
    rw [G.adj_comm k j, mul_right_comm (x i)]
    simp only [and_left_comm]
  unfold triples at h₂ h₃ ⊢
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [h₂, h₃]

private lemma triangle_degree {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {w : Fin n → ℝ} (hw : 0 ≤ w) (hsum : mass w = 1)
    {i j k : Fin n} (hij : G.Adj i j) (hik : G.Adj i k) (hjk : G.Adj j k) :
    deg G w i + deg G w j + deg G w k ≤ 2 := by
  calc
    _ ≤ ∑ l, 2 * w l := by
      unfold weightedDegree
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have hn : ¬ (G.Adj i l ∧ G.Adj j l ∧ G.Adj k l) := by
        rintro ⟨hil, hjl, hkl⟩
        exact no_triangle (neighborhood_triangle_free G hG (v := l))
          hil.symm hjl.symm hkl.symm hij hik hjk
      by_cases hi : G.Adj i l <;> by_cases hj : G.Adj j l <;> by_cases hk : G.Adj k l <;>
        simp only [hi, hj, hk, ite_true, ite_false, true_and, not_true_eq_false] at hn ⊢ <;>
        first | exact hn.elim | linarith only [show 0 ≤ w l from hw l]
    _ = 2 := by rw [← Finset.mul_sum, show ∑ l, w l = 1 from hsum, mul_one]

/-- Each triangle has total deficit at least 1 − 3c. Charging each deficit
to its vertex leaves twice the edge mass in that vertex's exterior neighborhood. -/
private lemma triangle_upper {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {w y : Fin n → ℝ} (hw : 0 ≤ w) (hsum : mass w = 1) (hy : 0 ≤ y)
    {d c δ : ℝ} (hm : mass y = c) (hd : d + c = 1)
    (hmax : ∀ i, y i ≠ 0 → deg G w i ≤ d) (hδ : c * δ = d * c - mix G y w) :
    (1 - 3 * c) * pairs G y (common G y) ≤ 3 * (c ^ 2 / 2) * (c * δ) := by
  let q := fun i => d - deg G w i
  have hcount : triples G y (fun _ _ _ => 1 - 3 * c) ≤
      triples G y (fun i j k => q i + q j + q k) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => ?_
    unfold triWeight
    split
    · rename_i h
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (hy i) (hy j)) (hy k))
      unfold q
      linarith only [hd, triangle_degree hG hw hsum h.1 h.2.1 h.2.2]
    · simp
  have hqsum : (∑ i, y i * q i) = c * δ := by
    simp only [q, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change mass y * d - mix G y w = c * δ
    rw [hδ, hm, mul_comm c d]
  have hweight (i : Fin n) : 0 ≤ y i * q i := by
    by_cases h : y i = 0
    · simp [h]
    exact mul_nonneg (hy i) (sub_nonneg.mpr (hmax i h))
  have hlink (i : Fin n) : 2 * edgeSum G (restrictTo (G.neighborSet i) y) ≤ c ^ 2 / 2 := by
    have hM := weighted_mantel_on_set G (G.neighborSet i) y hy
      (neighborhood_triangle_free G hG)
    have hm' : mass (restrictTo (G.neighborSet i) y) ≤ c :=
      (Finset.sum_le_sum fun j _ => restrict_le hy (G.neighborSet i) j).trans_eq hm
    have hm0 : 0 ≤ mass (restrictTo (G.neighborSet i) y) := scalarMass_nonneg (restrictTo_nonneg hy)
    linarith only [hM, pow_le_pow_left₀ hm0 hm' 2]
  rw [triples_const, triples_vertex_sum, triples_first] at hcount
  rw [mul_comm (1 - 3 * c)]
  refine hcount.trans ?_
  rw [← hqsum, mul_assoc (3 : ℝ), mul_comm (c ^ 2 / 2), Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hlink i) (hweight i)) (by norm_num)

private lemma triangle_bound {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {w x y : Fin n → ℝ} {X : Set (Fin n)} {z δ : ℝ}
    (hw : 0 ≤ w) (hsum : mass w = 1) (h : First G w X x y z δ)
    (hc : mass y ≤ 1 / 3) : (1 - 3 * mass y) * (4 * z - 1) ≤ 3 * δ := by
  have lo := triangle_lower G h.hy h.pos rfl h.outside
  have hi := triangle_upper hG hw hsum h.hy rfl h.total h.maxDeg h.deficit
  apply Algebra.triangle_linear (tau := pairs G y (common G y) / 6) h.pos
    (by linarith only [hc])
  · linarith only [lo]
  · linarith only [hi]

/-! ## The score maximum and the two ellipses -/

/-- A neighbor's contribution is its mass times its degree in the first part. -/
private def score (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  deg G (fun j => x j * deg G x j)

private lemma score_eq (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    score G x i = mix G (restrictTo (G.neighborSet i) x) x := by
  unfold score mix
  rw [weightedDegree]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j <;> simp [restrictTo, hij]

private lemma score_sum (G : SimpleGraph (Fin n)) (x u : Fin n → ℝ) :
    (∑ i, u i * score G x i) = ∑ i, x i * deg G x i * deg G u i :=
  mix_symm G u (fun i => x i * deg G x i)

private lemma max_score (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} {X : Set (Fin n)}
    (hx : 0 ≤ x) (hX : Function.support x ⊆ X) (hm : 0 < mass x) (he : 0 < edgeSum G x) :
    ∃ u ∈ X, 0 < score G x u ∧ ∀ i ∈ X, score G x i ≤ score G x u := by
  let A := Finset.univ.filter fun i => i ∈ X
  have hA (i : Fin n) : i ∈ A ↔ i ∈ X := by simp [A]
  have hn : A.Nonempty := by
    by_contra h
    have hz : mass x = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hi
      exact h ⟨i, (hA i).mpr (hX hi)⟩
    exact hm.ne' hz
  obtain ⟨u, hu, hmax⟩ := A.exists_max_image (score G x) hn
  have hub (i : Fin n) (hi : i ∈ X) := hmax i ((hA i).mpr hi)
  refine ⟨u, (hA u).mp hu, ?_, hub⟩
  have hb := sum_bound (f := score G x) hx (fun i hi => hub i (hX hi))
  rw [score_sum] at hb
  simp only [mul_assoc, ← sq] at hb
  have hcs := moment_bound hx hm (deg G x)
  change mix G x x ^ 2 ≤ _ at hcs
  rw [mix_self] at hcs
  have h₂ : 0 < ∑ i, x i * deg G x i ^ 2 :=
    pos_of_mul_pos_right ((sq_pos_of_pos (mul_pos (by norm_num) he)).trans_le hcs) hm.le
  exact pos_of_mul_pos_right (h₂.trans_le hb) hm.le

private lemma indep_degree (G : SimpleGraph (Fin n)) {p : Fin n → ℝ}
    (hi : G.CliqueFreeOn (Function.support p) 2) (i : Fin n) (hi' : p i ≠ 0) :
    deg G p i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : p j = 0
  · simp [hj]
  have hne : ¬ G.Adj i j := fun hij => G.cliqueFreeOn_two.mp hi hi' hj hij.ne hij
  simp [hne]

private lemma indep_cost (G : SimpleGraph (Fin n)) {p : Fin n → ℝ}
    (hi : G.CliqueFreeOn (Function.support p) 2) : edgeSum G p = 0 := by
  have h : mix G p p = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    rw [indep_degree G hi i hpi, mul_zero]
  rw [mix_self] at h
  linarith only [h]

private def mixedMoment (G : SimpleGraph (Fin n)) (p r : Fin n → ℝ) (K : ℝ) : ℝ :=
  ∑ i, r i * ((deg G p i + deg G r i) * (deg G p i + K * deg G r i))

/-- Multiply the score inequality by the weights on P and by K times the
weights on R. Here K = 1/θ, so both applications use integral coefficients. -/
private lemma score_bound (G : SimpleGraph (Fin n)) {p r : Fin n → ℝ} {t : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hi : G.CliqueFreeOn (Function.support p) 2)
    (hmax : ∀ i, (p + r) i ≠ 0 → score G (p + r) i ≤ t) {K : ℝ} (hk : 0 ≤ K) :
    K * (∑ i, p i * deg G r i ^ 2) + mixedMoment G p r K ≤ (mass p + K * mass r) * t := by
  have hp' := sum_bound (f := score G (p + r)) hp (fun i hpi =>
    hmax i (ne_of_gt (add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (show 0 ≤ p i from hp i) (Ne.symm hpi)) (hr i))))
  have hr' := sum_bound (f := score G (p + r)) hr (fun i hri =>
    hmax i (ne_of_gt (add_pos_of_nonneg_of_pos (hp i)
      (lt_of_le_of_ne (show 0 ≤ r i from hr i) (Ne.symm hri)))))
  calc
    _ = (∑ i, p i * score G (p + r) i) + K * (∑ i, r i * score G (p + r) i) := by
      rw [score_sum, score_sum]
      unfold mixedMoment
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.add_apply, deg_add]
      by_cases hpi : p i = 0
      · rw [hpi]
        ring
      · rw [indep_degree G hi i hpi]
        ring
    _ ≤ mass p * t + K * (mass r * t) := add_le_add hp' (mul_le_mul_of_nonneg_left hr' hk)
    _ = _ := by ring

/-- Expanding the square leaves exactly the second moment of the degrees
inside R. Its coefficient vanishes at K = 1. -/
private lemma mixed_moment_bound (G : SimpleGraph (Fin n)) (p : Fin n → ℝ)
    {r : Fin n → ℝ} (hr : 0 ≤ r) (hR : 0 < mass r)
    (hf : G.CliqueFreeOn (Function.support r) 3) (K : ℝ) :
    (2 * mix G p r + (K + 1) * (2 * edgeSum G r)) ^ 2 ≤
      mass r * (4 * mixedMoment G p r K + (K - 1) ^ 2 * (mass r * edgeSum G r)) := by
  let f := fun i => 2 * deg G p i + (K + 1) * deg G r i
  have hf₁ : (∑ i, r i * f i) = 2 * mix G p r + (K + 1) * (2 * edgeSum G r) := by
    rw [mix_symm G p, ← mix_self]
    unfold mix f
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hf₂ : (∑ i, r i * f i ^ 2) =
      4 * mixedMoment G p r K + (K - 1) ^ 2 * (∑ i, r i * deg G r i ^ 2) := by
    unfold mixedMoment f
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcs := moment_bound hr hR f
  rw [hf₁, hf₂] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (triangle_free_moment G hr hf) (sq_nonneg _)) _) hR.le)

/-- The two weighted variances are nonnegative by `moment_bound`. Multiplying
by 4PR clears both means before the final substitutions t = PRh and s = R²g. -/
private lemma score_quadratic (G : SimpleGraph (Fin n)) {p r : Fin n → ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hP : 0 < mass p) (hR : 0 < mass r)
    (hi : G.CliqueFreeOn (Function.support p) 2) (hf : G.CliqueFreeOn (Function.support r) 3)
    (hmax : ∀ i, (p + r) i ≠ 0 → score G (p + r) i ≤ mix G p r) {K : ℝ} (hk : 0 ≤ K) :
    4 * K * mass r * mix G p r ^ 2 +
        mass p * (2 * mix G p r + (K + 1) * (2 * edgeSum G r)) ^ 2 -
        mass p * (K - 1) ^ 2 * mass r ^ 2 * edgeSum G r ≤
      4 * mass p * mass r * (mass p + K * mass r) * mix G p r := by
  have h₁ := moment_bound hp hP (deg G r)
  change mix G p r ^ 2 ≤ _ at h₁
  have h₂ := mixed_moment_bound G p hr hR hf K
  have h₃ := score_bound G hp hr hi hmax hk
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * K * mass r by positivity),
    mul_le_mul_of_nonneg_left h₂ hP.le,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4 * mass p * mass r by positivity)]

private lemma ellipses (G : SimpleGraph (Fin n)) {p r : Fin n → ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hP : 0 < mass p) (hR : 0 < mass r)
    (hi : G.CliqueFreeOn (Function.support p) 2) (hf : G.CliqueFreeOn (Function.support r) 3)
    (hmax : ∀ i, (p + r) i ≠ 0 → score G (p + r) i ≤ mix G p r)
    {g h : ℝ} (hs : edgeSum G r = mass r ^ 2 * g) (ht : mix G p r = mass p * mass r * h) :
    ellipseQ1 (mass p) (mass r) g (1 - h) ≤ 0 ∧
    ellipseQHalf (mass p) (mass r) g (1 - h) ≤ 0 := by
  have hscale : 0 < mass p * mass r ^ 2 := by positivity
  constructor
  · have hb := score_quadratic G hp hr hP hR hi hf hmax (K := 1) (by norm_num)
    rw [hs, ht] at hb
    have eq := Algebra.theta_one (mass p) (mass r) g h
    apply le_of_mul_le_mul_left _ hscale
    rw [mul_zero]
    change mass p * mass r ^ 2 * Algebra.ellipse (4 * mass r ^ 2) (2 * mass p * mass r)
      (mass p * (mass p + mass r)) (4 * mass p * mass r) g (1 - h) ≤ 0
    rw [eq]
    linarith only [hb]
  · have hb := score_quadratic G hp hr hP hR hi hf hmax (K := 2) (by norm_num)
    rw [hs, ht] at hb
    have eq := Algebra.theta_half (mass p) (mass r) g h
    apply le_of_mul_le_mul_left _ hscale
    rw [mul_zero]
    change mass p * mass r ^ 2 * Algebra.ellipse (36 * mass r ^ 2) (12 * mass p * mass r)
      (4 * mass p ^ 2 + 8 * mass p * mass r) (24 * mass p * mass r - mass r ^ 2) g (1 - h) ≤ 0
    rw [eq]
    linarith only [hb]

private structure Second (G : SimpleGraph (Fin n)) (x p r : Fin n → ℝ) (g h : ℝ) : Prop where
  hp : 0 ≤ p
  hr : 0 ≤ r
  split : x = p + r
  hP : 0 < mass p
  hR : 0 < mass r
  independent : edgeSum G p = 0
  internal : edgeSum G r = mass r ^ 2 * g
  between : mix G p r = mass p * mass r * h
  gBox : 0 ≤ g ∧ g ≤ 1 / 4
  hBox : 0 ≤ h ∧ h ≤ 1
  one : ellipseQ1 (mass p) (mass r) g (1 - h) ≤ 0
  half : ellipseQHalf (mass p) (mass r) g (1 - h) ≤ 0

private lemma second_split (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} {X : Set (Fin n)}
    (hx : 0 ≤ x) (hX : Function.support x ⊆ X) (hf : G.CliqueFreeOn X 3)
    (hm : 0 < mass x) (he : 0 < edgeSum G x) : ∃ p r g h, Second G x p r g h := by
  obtain ⟨u, hu, ht, hub⟩ := max_score G hx hX hm he
  let p := restrictTo (G.neighborSet u) x
  let r := restrictTo (G.neighborSet u)ᶜ x
  have hp : 0 ≤ p := restrictTo_nonneg hx
  have hr : 0 ≤ r := restrictTo_nonneg hx
  have hpr : x = p + r := (restrictTo_complement_add (G.neighborSet u) x).symm
  have hsub {z : Fin n → ℝ} (hz : 0 ≤ z) (hle : z ≤ x) : Function.support z ⊆ X := by
    intro i hi
    exact hX ((lt_of_le_of_ne (show 0 ≤ z i from hz i) (Ne.symm hi)).trans_le (hle i)).ne'
  have hi : G.CliqueFreeOn (Function.support p) 2 := by
    refine SimpleGraph.CliqueFreeOn.subset G ?_ (hf.of_succ G hu)
    exact fun i hi' => ⟨hsub hp (restrict_le hx _) hi', support_restrictTo_subset _ x hi'⟩
  have hf' := SimpleGraph.CliqueFreeOn.subset G (hsub hr (restrict_le hx _)) hf
  have hep := indep_cost G hi
  have hscore : score G x u = mix G p r := by
    rw [score_eq]
    change mix G p x = mix G p r
    conv_lhs => rhs; rw [hpr]
    rw [mix_add_right, mix_self, hep, mul_zero, zero_add]
  rw [hscore] at ht
  have hmax (i : Fin n) (hi' : (p + r) i ≠ 0) : score G (p + r) i ≤ mix G p r := by
    rw [← hpr] at hi' ⊢
    exact (hub i (hX hi')).trans_eq hscore
  have hcap := (mix_bounds G hp hr).2
  have hprod := ht.trans_le hcap
  have hP := pos_of_mul_pos_left hprod (scalarMass_nonneg hr)
  have hR := pos_of_mul_pos_right hprod hP.le
  let g := edgeSum G r / mass r ^ 2
  let h := mix G p r / (mass p * mass r)
  have hg0 : 0 ≤ g := div_nonneg (edgeSum_nonneg G hr) (sq_nonneg _)
  have hg1 : g ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by
    linarith only [mantel G hr (Set.Subset.refl _) hf'])
  have hh0 : 0 ≤ h := (div_pos ht hprod).le
  have hh1 : h ≤ 1 := (div_le_one hprod).mpr hcap
  have hs : edgeSum G r = mass r ^ 2 * g := (mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne')).symm
  have ht' : mix G p r = mass p * mass r * h := (mul_div_cancel₀ _ hprod.ne').symm
  obtain ⟨h₁, h₂⟩ := ellipses G hp hr hP hR hi hf' hmax hs ht'
  exact ⟨p, r, g, h, hp, hr, hpr, hP, hR, hep, hs, ht', ⟨hg0, hg1⟩, ⟨hh0, hh1⟩, h₁, h₂⟩

/-! ## Ordering the two parts and choosing the cut -/

private def portion (x : Fin n → ℝ) (m : ℝ) : Fin n → ℝ := (m / mass x) • x

private lemma portion_nonneg {x : Fin n → ℝ} (hx : 0 ≤ x) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ portion x m :=
  fun i => mul_nonneg (div_nonneg hm (scalarMass_nonneg hx)) (hx i)

private lemma portion_mass {x : Fin n → ℝ} (hx : 0 < mass x) (m : ℝ) :
    mass (portion x m) = m := (mass_scale _ _).trans (div_mul_cancel₀ _ hx.ne')

private lemma portion_zero (x : Fin n → ℝ) : portion x 0 = 0 := by
  funext i
  simp [portion]

private lemma portion_full {x : Fin n → ℝ} (hx : 0 < mass x) : portion x (mass x) = x := by
  simp [portion, div_self hx.ne']

private lemma portion_join {x : Fin n → ℝ} (hx : 0 < mass x) (m : ℝ) :
    portion x m + portion x (mass x - m) = x := by
  funext i
  simp only [portion, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← add_mul, ← add_div, add_sub_cancel, div_self hx.ne', one_mul]

private def left (s y : Fin n → ℝ) (q : ℝ) : Fin n → ℝ :=
  portion s (1 / 2 - q) + portion y q

private def right (s t y : Fin n → ℝ) (q : ℝ) : Fin n → ℝ :=
  portion s (mass s - (1 / 2 - q)) + t + portion y (mass y - q)

private structure Sides (G : SimpleGraph (Fin n)) (w s t y : Fin n → ℝ) : Prop where
  hs : 0 ≤ s
  ht : 0 ≤ t
  hy : 0 ≤ y
  ha : 0 < mass s
  hb : 0 < mass t
  hc : 0 < mass y
  small : mass y < 1 / 2
  total : mass s + mass t + mass y = 1
  split : w = s + t + y
  free : G.CliqueFreeOn (Function.support (s + t)) 3
  fail : Fails G w

private structure Start (G : SimpleGraph (Fin n)) (s t y : Fin n → ℝ)
    (large : Bool) (y₀ : ℝ) : Prop where
  eq : y₀ = if large then 0 else 1 / 2 - mass s
  big : large = true → 1 / 2 ≤ mass s
  small : large = false → mass s < 1 / 2 ∧ mass t < 1 / 2
  cost : C_cert < edgeSum G (right s t y y₀)

section Cuts
variable {G : SimpleGraph (Fin n)} {w s t y : Fin n → ℝ}

private lemma Sides.swap (h : Sides G w s t y) : Sides G w t s y :=
  ⟨h.ht, h.hs, h.hy, h.hb, h.ha, h.hc, h.small, by rw [add_comm (mass t)]; exact h.total,
    by rw [add_comm t]; exact h.split, by rw [add_comm t]; exact h.free, h.fail⟩

private lemma Sides.sum_cut (h : Sides G w s t y) (q : ℝ) :
    left s y q + right s t y q = w := by
  unfold left right
  calc
    _ = (portion s (1 / 2 - q) + portion s (mass s - (1 / 2 - q))) + t +
        (portion y q + portion y (mass y - q)) := by ac_rfl
    _ = _ := by rw [portion_join h.ha, portion_join h.hc, ← h.split]

private lemma Sides.valid (h : Sides G w s t y) {q : ℝ} (hq : 0 ≤ q)
    (hqa : 1 / 2 - q ≤ mass s) (hqc : q ≤ mass y) :
    0 ≤ left s y q ∧ 0 ≤ right s t y q ∧ mass (left s y q) = 1 / 2 ∧
    mass (right s t y q) = 1 / 2 ∧
    C_cert < max (edgeSum G (left s y q)) (edgeSum G (right s t y q)) := by
  have hl : 0 ≤ left s y q :=
    fun i => add_nonneg (portion_nonneg h.hs (sub_nonneg.mpr (hqc.trans h.small.le)) i)
      (portion_nonneg h.hy hq i)
  have hr : 0 ≤ right s t y q :=
    fun i => add_nonneg (add_nonneg (portion_nonneg h.hs (sub_nonneg.mpr hqa) i) (h.ht i))
      (portion_nonneg h.hy (sub_nonneg.mpr hqc) i)
  have ml : mass (left s y q) = 1 / 2 := by
    rw [left, mass_add, portion_mass h.ha, portion_mass h.hc, sub_add_cancel]
  have mr : mass (right s t y q) = 1 / 2 := by
    rw [right, mass_add, mass_add, portion_mass h.ha, portion_mass h.hc]
    linarith only [h.total]
  refine ⟨hl, hr, ml, mr, ?_⟩
  have he := h.sum_cut q
  have hbox (i : Fin n) : 0 ≤ left s y q i ∧ left s y q i ≤ w i :=
    ⟨hl i, (le_add_of_nonneg_right (hr i)).trans_eq (congrFun he i)⟩
  have hf := h.fail _ hbox (show 2 * mass (left s y q) = 1 by rw [ml]; norm_num)
  have eq : (fun i => w i - left s y q i) = right s t y q := by
    funext i
    rw [← congrFun he i, Pi.add_apply, add_sub_cancel_left]
  rwa [eq] at hf

private lemma Sides.mantel_half (h : Sides G w s t y) {u : Fin n → ℝ}
    (hu : 0 ≤ u) (hm : mass u = 1 / 2)
    (hsupp : ∀ i, s i = 0 → t i = 0 → u i = 0) : edgeSum G u ≤ 1 / 16 := by
  have hsub : Function.support u ⊆ Function.support (s + t) := by
    intro i hi he
    change s i + t i = 0 at he
    have hs0 : 0 ≤ s i := h.hs i
    have ht0 : 0 ≤ t i := h.ht i
    exact hi (hsupp i (by linarith only [he, hs0, ht0]) (by linarith only [he, hs0, ht0]))
  exact (mantel G hu hsub h.free).trans (by rw [hm]; norm_num)

private lemma Sides.top (h : Sides G w s t y) (ha : 1 / 2 - mass y ≤ mass s) :
    C_cert < edgeSum G (left s y (mass y)) ∧ edgeSum G (right s t y (mass y)) ≤ 1 / 16 := by
  obtain ⟨_, hr, _, mr, hf⟩ := h.valid h.hc.le ha le_rfl
  have hb := h.mantel_half hr mr (by
    intro i hsi hti
    simp [right, portion, hsi, hti])
  exact ⟨(lt_max_iff.mp hf).resolve_right (not_lt.mpr (hb.trans threshold.le)), hb⟩

private lemma Sides.large_start (h : Sides G w s t y) (ha : 1 / 2 ≤ mass s) :
    Start G s t y true 0 := by
  obtain ⟨hl, _, ml, _, hf⟩ := h.valid le_rfl (by rw [sub_zero]; exact ha) h.hc.le
  have hb := h.mantel_half hl ml (by
    intro i hsi _
    simp [left, portion, hsi])
  exact ⟨rfl, fun _ => ha, by simp, (lt_max_iff.mp hf).resolve_left
    (not_lt.mpr (hb.trans threshold.le))⟩

private lemma Sides.endpoint_swap (h : Sides G w s t y) :
    right s t y (1 / 2 - mass s) = left t y (1 / 2 - mass t) := by
  have he : mass y - (1 / 2 - mass s) = 1 / 2 - mass t := by linarith only [h.total]
  rw [right, left, sub_sub_cancel, sub_self, portion_zero, zero_add, sub_sub_cancel,
    portion_full h.hb, he]

private lemma Sides.choose_start (h : Sides G w s t y) :
    ∃ large y₀, Start G s t y large y₀ ∨ Start G t s y large y₀ := by
  rcases le_or_gt (1 / 2) (mass s) with ha | ha
  · exact ⟨true, 0, Or.inl (h.large_start ha)⟩
  rcases le_or_gt (1 / 2) (mass t) with hb | hb
  · exact ⟨true, 0, Or.inr (h.swap.large_start hb)⟩
  obtain ⟨_, _, _, _, hf⟩ := h.valid (sub_nonneg.mpr ha.le)
    (by rw [sub_sub_cancel]) (by linarith only [h.total, hb])
  rcases lt_max_iff.mp hf with hl | hr
  · exact ⟨false, 1 / 2 - mass t, Or.inr ⟨rfl, by simp, fun _ => ⟨hb, ha⟩,
      by rw [h.swap.endpoint_swap]; exact hl⟩⟩
  · exact ⟨false, 1 / 2 - mass s, Or.inl ⟨rfl, by simp, fun _ => ⟨ha, hb⟩, hr⟩⟩

private lemma Start.bounds {large : Bool} {y₀ : ℝ} (a : Start G s t y large y₀)
    (h : Sides G w s t y) :
    0 ≤ y₀ ∧ y₀ < mass y ∧ 1 / 2 - y₀ ≤ mass s := by
  rw [a.eq]
  cases large with
  | true =>
    exact ⟨le_rfl, h.hc, by simpa using a.big rfl⟩
  | false =>
    obtain ⟨ha, hb⟩ := a.small rfl
    exact ⟨sub_nonneg.mpr ha.le, by simpa only [Bool.false_eq_true, ite_false] using
      (show 1 / 2 - mass s < mass y by linarith only [h.total, hb]),
      by simp⟩

/-- Polarization cancels the quadratic term in the difference of the two costs. -/
private lemma Sides.affine (h : Sides G w s t y) (q₀ q₁ u : ℝ) :
    let D := fun q => edgeSum G (left s y q) - edgeSum G (right s t y q)
    D ((1 - u) * q₀ + u * q₁) = (1 - u) * D q₀ + u * D q₁ := by
  have hd (q : ℝ) : edgeSum G (left s y q) - edgeSum G (right s t y q) =
      (1 / 2 - q) / mass s * mix G s w + q / mass y * mix G y w - edgeSum G w := by
    calc
      _ = mix G (left s y q) w - edgeSum G w := by
        rw [← h.sum_cut q, mix_add_right, mix_self, cost_add]
        ring
      _ = _ := by rw [left, portion, portion, mix_add, mix_scale, mix_scale]
  dsimp only
  rw [hd, hd, hd]
  simp only [div_eq_mul_inv]
  ring

private lemma right_scale_lower (s t y : Fin n → ℝ) (q₀ q₁ u : ℝ)
    (h₀ : 0 ≤ right s t y q₀) (h₁ : 0 ≤ right s t y q₁) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1 - u) ^ 2 * edgeSum G (right s t y q₀) ≤
    edgeSum G (right s t y ((1 - u) * q₀ + u * q₁)) := by
  have he : right s t y ((1 - u) * q₀ + u * q₁) =
      (1 - u) • right s t y q₀ + u • right s t y q₁ := by
    funext i
    simp only [right, portion, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hL : 0 ≤ (1 - u) • right s t y q₀ := fun i => mul_nonneg (sub_nonneg.mpr hu') (h₀ i)
  have hR : 0 ≤ u • right s t y q₁ := fun i => mul_nonneg hu (h₁ i)
  rw [he, cost_add, cost_scale]
  exact le_trans (le_add_of_nonneg_right (edgeSum_nonneg G hR))
    (le_add_of_nonneg_right (mix_bounds G hL hR).1)

/-- If A starts below B, interpolate to equality. Otherwise move a controlled
distance from the starting point, retaining a strict lower bound on B. -/
private lemma interior_point {A B : ℝ → ℝ} {q₀ c : ℝ}
    (hc : q₀ < c) (hb : C_cert < B q₀) (ha : C_cert < A c) (hb' : B c ≤ 1 / 16)
    (hf : ∀ q, q₀ ≤ q → q ≤ c → C_cert < max (A q) (B q))
    (hd : ∀ u : ℝ, A ((1 - u) * q₀ + u * c) - B ((1 - u) * q₀ + u * c) =
      (1 - u) * (A q₀ - B q₀) + u * (A c - B c))
    (hsc : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (1 - u) ^ 2 * B q₀ ≤ B ((1 - u) * q₀ + u * c)) :
    ∃ q, q₀ < q ∧ q < c ∧ C_cert < A q ∧ C_cert < B q := by
  have hd₁ : 0 < A c - B c := by linarith only [ha, hb', threshold]
  have inside (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
      q₀ < (1 - u) * q₀ + u * c ∧ (1 - u) * q₀ + u * c < c := by
    constructor
    · linarith only [mul_pos hu (sub_pos.mpr hc)]
    · linarith only [mul_pos (sub_pos.mpr hu') (sub_pos.mpr hc)]
  rcases lt_or_ge (A q₀) (B q₀) with hlt | hge
  · let d := B q₀ - A q₀
    let D := d + (A c - B c)
    let u := d / D
    have hd₀ : 0 < d := sub_pos.mpr hlt
    have hD : 0 < D := add_pos hd₀ hd₁
    have hu : 0 < u := div_pos hd₀ hD
    have hu' : u < 1 := (div_lt_one hD).mpr (lt_add_of_pos_right _ hd₁)
    obtain ⟨hl, hr⟩ := inside u hu hu'
    have he : A ((1 - u) * q₀ + u * c) = B ((1 - u) * q₀ + u * c) := by
      have hmul : u * D = d := div_mul_cancel₀ _ hD.ne'
      unfold D d at hmul
      linarith only [hd u, hmul]
    have hg := hf _ hl.le hr.le
    rw [he, max_self] at hg
    exact ⟨_, hl, hr, hg.trans_eq he.symm, hg⟩
  · have hb₀ : 0 < B q₀ := (show (0 : ℝ) < 1 / 16 by norm_num).trans (threshold.trans hb)
    let u := (B q₀ - C_cert) / (4 * B q₀)
    have hD : 0 < 4 * B q₀ := by positivity
    have hu : 0 < u := div_pos (sub_pos.mpr hb) hD
    have hu' : u < 1 := (div_lt_one hD).mpr (by linarith only [hb₀, threshold])
    obtain ⟨hl, hr⟩ := inside u hu hu'
    have hmul : u * (4 * B q₀) = B q₀ - C_cert := div_mul_cancel₀ _ hD.ne'
    have hB : C_cert < B ((1 - u) * q₀ + u * c) := by
      refine lt_of_lt_of_le ?_ (hsc u hu.le hu'.le)
      linarith only [hmul, hb, mul_nonneg (sq_nonneg u) hb₀.le]
    refine ⟨_, hl, hr, ?_, hB⟩
    linarith only [hd u, hB, mul_pos hu hd₁,
      mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hge)]

private lemma Sides.interior (b : Sides G w s t y) {large : Bool} {y₀ : ℝ}
    (a : Start G s t y large y₀) :
    ∃ q, y₀ < q ∧ q < mass y ∧ C_cert < edgeSum G (left s y q) ∧
      C_cert < edgeSum G (right s t y q) := by
  obtain ⟨h₀, hc, ha⟩ := a.bounds b
  have hcap : 1 / 2 - mass y ≤ mass s := by linarith only [hc, ha]
  obtain ⟨hl, hr⟩ := b.top hcap
  apply interior_point (A := fun q => edgeSum G (left s y q))
    (B := fun q => edgeSum G (right s t y q)) hc a.cost hl hr
  · intro q hq hq'
    exact (b.valid (h₀.trans hq) (by linarith only [hq, ha]) hq').2.2.2.2
  · exact b.affine y₀ (mass y)
  · intro u hu hu'
    exact right_scale_lower s t y y₀ (mass y) u (b.valid h₀ ha hc.le).2.1
      (b.valid b.hc.le hcap le_rfl).2.1 hu hu'

end Cuts

/-! ## Missing cross-edge densities and exact cut costs -/

/-- In either order the nonindependent part carries the entire internal
edge mass. The two ellipse arguments always retain the order P, R. -/
private structure Shape (G : SimpleGraph (Fin n)) (s t : Fin n → ℝ)
    (ind : Bool) (g h : ℝ) : Prop where
  first : edgeSum G s = mass s ^ 2 * (if ind then 0 else g)
  second : edgeSum G t = mass t ^ 2 * (if ind then g else 0)
  between : mix G s t = mass s * mass t * h
  one : ellipseQ1 (if ind then mass s else mass t) (if ind then mass t else mass s)
    g (1 - h) ≤ 0
  half : ellipseQHalf (if ind then mass s else mass t) (if ind then mass t else mass s)
    g (1 - h) ≤ 0

private structure Densities (G : SimpleGraph (Fin n)) (s t y : Fin n → ℝ)
    (α β z δ : ℝ) : Prop where
  boxS : 0 ≤ α ∧ α ≤ 1
  boxT : 0 ≤ β ∧ β ≤ 1
  fromS : mix G s y = mass s * mass y * (1 - α)
  fromT : mix G t y = mass t * mass y * (1 - β)
  outside : edgeSum G y = mass y ^ 2 * z
  average : mass s * α + mass t * β = 2 * mass y * z + δ

section Prices
variable {G : SimpleGraph (Fin n)} {w s t y : Fin n → ℝ} {X : Set (Fin n)}
  {ind : Bool} {g h z δ α β : ℝ}

private lemma missing (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (ha : 0 < mass x) (hc : 0 < mass y) :
    ∃ α : ℝ, (0 ≤ α ∧ α ≤ 1) ∧ mix G x y = mass x * mass y * (1 - α) := by
  have hpos := mul_pos ha hc
  obtain ⟨hlo, hhi⟩ := mix_bounds G hx hy
  refine ⟨1 - mix G x y / (mass x * mass y),
    ⟨sub_nonneg.mpr ((div_le_one hpos).mpr hhi), sub_le_self _ (div_nonneg hlo hpos.le)⟩, ?_⟩
  rw [sub_sub_cancel, mul_div_cancel₀ _ hpos.ne']

private lemma densities (f : First G w X (s + t) y z δ) (b : Sides G w s t y) :
    ∃ α β, Densities G s t y α β z δ := by
  obtain ⟨α, hα, hs⟩ := missing G b.hs b.hy b.ha b.hc
  obtain ⟨β, hβ, ht⟩ := missing G b.ht b.hy b.hb b.hc
  have hd := f.deficit
  rw [f.split, mass_add, mix_add_right, mix_self, mix_symm G y (s + t),
    mix_add, hs, ht, f.outside] at hd
  refine ⟨α, β, hα, hβ, hs, ht, f.outside, ?_⟩
  apply mul_left_cancel₀ b.hc.ne'
  linarith only [hd]

private lemma cost_portion {x : Fin n → ℝ} {v : ℝ} (ha : 0 < mass x)
    (he : edgeSum G x = mass x ^ 2 * v) (m : ℝ) :
    edgeSum G (portion x m) = m ^ 2 * v := by
  rw [portion, cost_scale, he, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ ha.ne']

private lemma mix_portions {x y : Fin n → ℝ} {v : ℝ} (ha : 0 < mass x)
    (hb : 0 < mass y) (he : mix G x y = mass x * mass y * v) (m l : ℝ) :
    mix G (portion x m) (portion y l) = m * l * v := by
  rw [portion, portion, mix_scale, mix_scale_right, he]
  calc
    _ = (m / mass x * mass x) * (l / mass y * mass y) * v := by ring
    _ = _ := by rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']

private lemma profile_cost (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) (m l q : ℝ) :
    edgeSum G (portion s m + portion t l + portion y q) =
      chi ind m l * g + m * l * h + (m * (1 - α) + l * (1 - β)) * q + q ^ 2 * z := by
  rw [cost_add, cost_add, mix_add, cost_portion b.ha o.first, cost_portion b.hb o.second,
    cost_portion b.hc ρ.outside, mix_portions b.ha b.hb o.between, mix_portions b.ha b.hc ρ.fromS,
    mix_portions b.hb b.hc ρ.fromT]
  cases ind <;> simp only [chi, ite_true, Bool.false_eq_true, ite_false] <;> ring

private lemma density_cost (f : First G w X (s + t) y z δ) (o : Shape G s t ind g h) :
    rowJ C_cert (mass s) (mass t) (mass y) (mass (s + t)) (if ind then mass t else mass s)
      g h z = edgeSum G w - 4 * C_cert + mass y * δ := by
  rw [rowJ, f.cost, cost_add, o.first, o.second, o.between]
  cases ind <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

private lemma left_cost (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) (q : ℝ) :
    rowL ind C_cert q g z = edgeSum G (left s y q) - C_cert + (1 / 2 - q) * q * α := by
  have he := profile_cost b o ρ (1 / 2 - q) 0 q
  rw [portion_zero, add_zero] at he
  rw [left, he, rowL]
  ring

private lemma right_cost (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) (q : ℝ) :
    rowU ind C_cert (mass s) (mass t) (mass y) q g h z =
      edgeSum G (right s t y q) - C_cert - (1 / 2 - q) * (mass y - q) * α + (mass y - q) * δ := by
  have he := profile_cost b o ρ (mass s - (1 / 2 - q)) (mass t) (mass y - q)
  rw [portion_full b.hb] at he
  rw [right, he, rowU]
  have hd : δ = mass s * α + mass t * β - 2 * mass y * z := by linarith only [ρ.average]
  rw [hd]
  ring

private lemma other_cost (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) :
    let r := 1 / 2 - mass y
    rowV ind C_cert (mass t) (mass y) r g z =
      mass t * (edgeSum G (left t y (mass y)) - C_cert) - mass s * r * mass y * α + r * mass y * δ := by
  have he := profile_cost b o ρ 0 (1 / 2 - mass y) (mass y)
  rw [portion_zero, zero_add] at he
  dsimp only
  rw [left, he, rowV]
  have hd : δ = mass s * α + mass t * β - 2 * mass y * z := by linarith only [ρ.average]
  rw [hd]
  ring

end Prices

/-! ## Cancellation of the unknown cross density

Each strict lower bound keeps the full deficit. Thus the same ten
calculations apply both before and after using the triangle inequality.
-/

private structure RowBounds (ind large : Bool) (a b c d r y y₀ g h z δ α : ℝ) : Prop where
  ha : 0 < a
  hc : 0 < c
  hr : 0 < r
  hy₀ : 0 ≤ y₀
  hlo : y₀ < y
  hhi : y < c
  hsmall : c < 1 / 2
  box : 0 ≤ α ∧ α ≤ 1
  J : c * δ < rowJ C_cert a b c d (if ind then b else a) g h z
  L : (1 / 2 - y) * y * α < rowL ind C_cert y g z
  Lc : r * c * α < rowL ind C_cert c g z
  U : -((1 / 2 - y) * (c - y) * α) + (c - y) * δ < rowU ind C_cert a b c y g h z
  U₀ : -((1 / 2 - y₀) * (c - y₀) * α) + (c - y₀) * δ < rowU ind C_cert a b c y₀ g h z
  V : large = false → -(a * r * c * α) + r * c * δ < rowV ind C_cert b c r g z

private lemma cancel_pair {l t α k δ L U : ℝ} (hl : 0 < l) (ht : 0 < t)
    (hL : l * α < L) (hU : -(t * α) + k * δ < U) :
    l * k * δ < t * L + l * U := by
  linarith only [mul_lt_mul_of_pos_left hL ht, mul_lt_mul_of_pos_left hU hl]

private lemma RowBounds.base {ind large : Bool} {a b c d r y y₀ g h z δ α : ℝ}
    (H : RowBounds ind large a b c d r y y₀ g h z δ α)
    (j : ℕ) (hj : j < 10) (hv : large = true → j ≠ 7 ∧ j ≠ 8) :
    0 ≤ rowKappa c r y y₀ j ∧
    rowKappa c r y y₀ j * δ < baseRowVal ind C_cert a b c d r y y₀ g h z j := by
  have hy := H.hy₀.trans_lt H.hlo
  have he := sub_pos.mpr H.hhi
  have he₀ := sub_pos.mpr (H.hlo.trans H.hhi)
  have hm := sub_pos.mpr (H.hhi.trans H.hsmall)
  have hm₀ := sub_pos.mpr (H.hlo.trans (H.hhi.trans H.hsmall))
  have hl := mul_pos hm hy
  have hrc := mul_pos H.hr H.hc
  have ht := mul_pos hm he
  have ht₀ := mul_pos hm₀ he₀
  have harc := mul_pos (mul_pos H.ha H.hr) H.hc
  have cases_j : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases cases_j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨H.hc.le, H.J⟩
  · refine ⟨le_rfl, ?_⟩
    change 0 * δ < rowL ind C_cert y g z
    rw [zero_mul]
    exact (mul_nonneg hl.le H.box.1).trans_lt H.L
  · refine ⟨le_rfl, ?_⟩
    change 0 * δ < rowL ind C_cert c g z
    rw [zero_mul]
    exact (mul_nonneg hrc.le H.box.1).trans_lt H.Lc
  · refine ⟨(mul_pos he hy).le, ?_⟩
    change (c - y) * y * δ < (c - y) * rowL ind C_cert y g z +
      y * rowU ind C_cert a b c y g h z
    linarith only [mul_lt_mul_of_pos_left H.L he, mul_lt_mul_of_pos_left H.U hy]
  · exact ⟨(mul_pos hl he₀).le, cancel_pair hl ht₀ H.L H.U₀⟩
  · exact ⟨(mul_pos hrc he).le, cancel_pair hrc ht H.Lc H.U⟩
  · exact ⟨(mul_pos hrc he₀).le, cancel_pair hrc ht₀ H.Lc H.U₀⟩
  · have hv' : large = false := Bool.eq_false_iff.mpr fun h' => (hv h').1 rfl
    exact ⟨(mul_pos hl hrc).le, cancel_pair hl harc H.L (H.V hv')⟩
  · have hv' : large = false := Bool.eq_false_iff.mpr fun h' => (hv h').2 rfl
    exact ⟨(mul_pos hrc hrc).le, cancel_pair hrc harc H.Lc (H.V hv')⟩
  · refine ⟨he₀.le, ?_⟩
    change (c - y₀) * δ < rowU ind C_cert a b c y₀ g h z + (1 / 2 - y₀) * (c - y₀)
    linarith only [H.U₀, mul_le_of_le_one_right ht₀.le H.box.2]

/-- Slots 11 and 12 follow too, since their deficit multipliers are zero. -/
private lemma RowBounds.all {ind large : Bool} {a b c d r y y₀ g h z δ α : ℝ}
    (H : RowBounds ind large a b c d r y y₀ g h z δ α) (hδ : 0 ≤ δ)
    (htri : c ≤ 1 / 3 → (1 - 3 * c) * (4 * z - 1) ≤ 3 * δ)
    (j : ℕ) (hj : j < 20)
    (hv : large = true → j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 17 ∧ j ≠ 18)
    (ht : 10 ≤ j → c ≤ 1 / 3) : 0 < rowVal ind C_cert a b c d r y y₀ g h z j := by
  have hv' (hl : large = true) : j % 10 ≠ 7 ∧ j % 10 ≠ 8 := by
    obtain ⟨_, _, _, _⟩ := hv hl
    omega
  obtain ⟨hk, hb⟩ := H.base (j % 10) (Nat.mod_lt _ (by decide)) hv'
  unfold rowVal
  dsimp only
  split
  · exact (mul_nonneg hk hδ).trans_lt hb
  · rename_i h10
    have ht' := htri (ht (le_of_not_gt h10))
    linarith only [hb, mul_le_mul_of_nonneg_left ht' hk]

private lemma row_bounds {G : SimpleGraph (Fin n)} {w s t y : Fin n → ℝ}
    {X : Set (Fin n)} {ind large : Bool} {g h z δ α β q q₀ : ℝ}
    (f : First G w X (s + t) y z δ) (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) (a : Start G s t y large q₀)
    (hp : 4 * C_cert < edgeSum G w) (hlo : q₀ < q) (hhi : q < mass y)
    (hl : C_cert < edgeSum G (left s y q)) (hr : C_cert < edgeSum G (right s t y q)) :
    RowBounds ind large (mass s) (mass t) (mass y) (mass (s + t)) (1 / 2 - mass y)
      q q₀ g h z δ α := by
  obtain ⟨h₀, hc, ha⟩ := a.bounds b
  have hh := (b.top (by linarith only [ha, hc])).1
  refine ⟨b.ha, b.hc, sub_pos.mpr b.small, h₀, hlo, hhi, b.small, ρ.boxS,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [density_cost f o]
    linarith only [hp]
  · rw [left_cost b o ρ]
    linarith only [hl]
  · rw [left_cost b o ρ]
    linarith only [hh]
  · rw [right_cost b o ρ]
    linarith only [hr]
  · rw [right_cost b o ρ]
    linarith only [a.cost]
  · intro hs
    have ht : 1 / 2 - mass y ≤ mass t := by linarith only [b.total, (a.small hs).1]
    have hw := (b.swap.top ht).1
    have hv := other_cost b o ρ
    dsimp only at hv
    rw [hv]
    linarith only [mul_pos b.hb (sub_pos.mpr hw)]

/-! ## Packaging the state in either order -/

private lemma assemble {G : SimpleGraph (Fin n)} {w s t y : Fin n → ℝ} {X : Set (Fin n)}
    {ind large : Bool} {g h z δ q₀ : ℝ}
    (f : First G w X (s + t) y z δ) (b : Sides G w s t y) (o : Shape G s t ind g h)
    (a : Start G s t y large q₀) (hp : 4 * C_cert < edgeSum G w)
    (hg : 0 ≤ g ∧ g ≤ 1 / 4) (hh : 0 ≤ h ∧ h ≤ 1)
    (htri : mass y ≤ 1 / 3 → (1 - 3 * mass y) * (4 * z - 1) ≤ 3 * δ) :
    Nonempty ScalarState := by
  obtain ⟨α, β, ρ⟩ := densities f b
  obtain ⟨q, hlo, hhi, hl, hr⟩ := b.interior a
  have rows := row_bounds f b o ρ a hp hlo hhi hl hr
  exact ⟨{
    indep := ind
    large := large
    a := mass s
    b := mass t
    c := mass y
    d := mass (s + t)
    r := 1 / 2 - mass y
    y := q
    y0 := q₀
    e := mass y - q
    g := g
    h := h
    z := z
    delta := δ
    ha_pos := b.ha
    hb_pos := b.hb
    hc_pos := b.hc
    hr_pos := sub_pos.mpr b.small
    hsum_abc := b.total
    hd_eq := by linarith only [f.total]
    hr_eq := rfl
    he_eq := rfl
    hy0_eq := a.eq
    hregime_large := a.big
    hregime_small := a.small
    hy_gt_y0 := hlo
    hy_lt_c := hhi
    hg_nonneg := hg.1
    hg_le := hg.2
    hh_nonneg := hh.1
    hh_le := hh.2
    hz_nonneg := f.zBox.1
    hz_le := f.zBox.2
    hdelta_nonneg := f.nonneg
    hellipse1 := o.one
    hellipseHalf := o.half
    htriangle := htri
    hrows := fun j hj _ _ => rows.all f.nonneg htri j hj
  }⟩

end Reduction

open Reduction

/-- A K₄-free normalized weighting with no successful fractional bisection
yields a scalar state with the strict rows required for its regime. -/
theorem graph_to_scalar_state {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1)
    (hfail : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) →
      2 * (∑ i, x i) = 1 →
      max (Game7.Round3.edgeSum G x) (Game7.Round3.edgeSum G (fun i => w i - x i)) >
        Game7.FinalClosure.C_cert) :
    Nonempty Game7.FinalClosure.ScalarState := by
  have hp := dense (G := G) (w := w) hw hsum hfail
  obtain ⟨X, x, y, z, δ, f⟩ := first_split hG hw hsum hp
  have tri := triangle_bound hG hw hsum f
  have hm : 0 < scalarMass x := by linarith only [f.total, f.small]
  obtain ⟨p, r, g, h, e⟩ := second_split G f.hx f.support f.free hm f.inside
  rw [e.split] at f
  have b : Sides G w p r y :=
    ⟨e.hp, e.hr, f.hy, e.hP, e.hR, f.pos, f.small, by rw [← Reduction.mass_add]; exact f.total,
      f.split, SimpleGraph.CliqueFreeOn.subset G f.support f.free, hfail⟩
  obtain ⟨large, q₀, a | a⟩ := b.choose_start
  · have o : Shape G p r true g h :=
      ⟨by simp [e.independent], e.internal, e.between, e.one, e.half⟩
    exact assemble f b o a hp e.gBox e.hBox tri
  · have o : Shape G r p false g h :=
      ⟨e.internal, by simp [e.independent],
        by rw [mix_symm, e.between, mul_comm (scalarMass p)], e.one, e.half⟩
    rw [add_comm p r] at f
    exact assemble f b.swap o a hp e.gBox e.hBox tri

end
end Game7.FinalClosure

-- ==================== ForestVerifier.lean ====================

/-!
# Kernel verification of the 471-leaf forest

Each occurrence of a leaf is checked in its own cell. For ordinary leaves
the expensive sparse products are certified by a packed integer evaluation
(Kronecker substitution). The packing is used only to prove acceptance by
the original checker. The final theorem uses `forest_sound` on all four
trees of `reduced`.

* First we prove ordering, homogeneity and size bounds for the sparse lists.
* We then show that a single bit mask detects negative coefficients and
  transfer that test through every operation used in an ordinary leaf.
* The four roots are proved by splitting the tree and checking individual
  leaves in the kernel. Contact leaves use the original radius test.
-/

/-!
## Order, degree and coefficient bounds

The sign test in the forest verifier will read the coefficients as digits.
For this we need three invariants of the original list operations. A list is
ordered without duplicate monomials, its monomials have a common degree, and
the sum of absolute values is bounded. None of these invariants requires an
assumption about which cancellations occur.
-/

namespace Game7.Round5.Packed

abbrev Term := Mono × Int

def degree (m : Mono) := m.e0 + m.e1 + m.e2 + m.e3

/-- The sum of the absolute coefficients bounds every digit before packing. -/
def mass : Poly4 → Nat
  | [] => 0
  | t :: p => t.2.natAbs + mass p

def Before (a b : Mono) : Prop := a.lt b = true

def Above (a : Mono) (p : Poly4) : Prop := ∀ t ∈ p, Before a t.1

structure Shape (d : Nat) (p : Poly4) : Prop where
  ordered : p.Pairwise (fun a b => Before a.1 b.1)
  homogeneous : ∀ t ∈ p, degree t.1 = d

variable {d e : Nat} {a b c : Mono} {p q : Poly4} {t : Term}

-- The sparse checker keeps its merge, division and multiplication helpers
-- private. In each abbreviation below, unification infers the helper from
-- the public operation's defining equation. The proof by reflexivity pins
-- the abbreviation to the actual implementation, including its recursion.
private def emit (t : Term) (p : Poly4) : Poly4 := if t.2 = 0 then p else t :: p

private def times (a : Term) (q : Poly4) : Poly4 :=
  q.map (fun b => (Mono.add a.1 b.1, a.2 * b.2))

private abbrev merge : Poly4 → Poly4 → Poly4 :=
  let get (op : Poly4 → Poly4 → Poly4)
      (_ : ∀ p q, addNorm p q = op (normalize p) (normalize q)) := op
  get _ (fun _ _ => rfl)

private abbrev divide : Poly4 → Int → Poly4 :=
  let get (op : Poly4 → Int → Poly4) (_ : ∀ p k, divExact p k = normalize (op p k)) := op
  get _ (fun _ _ => rfl)

private abbrev products : Poly4 → Poly4 → List Poly4 :=
  let get (op : Poly4 → Poly4 → List Poly4)
      (_ : ∀ p q, mulNorm p q = (op (normalize p) (normalize q)).foldr merge []) := op
  get _ (fun _ _ => rfl)

private abbrev insert : Term → (Poly4 → Poly4) → Poly4 → Poly4 :=
  let get (op : Term → (Poly4 → Poly4) → Poly4 → Poly4)
      (_ : ∀ t p, merge (t :: p) = op t (merge p)) := op
  get _ (fun _ _ => rfl)

private abbrev carry : Poly4 → List Poly4 → List Poly4 :=
  let get (op : Poly4 → List Poly4 → List Poly4)
      (_ : ∀ p q, products p q = p.foldr (fun a qs => op (times a q) qs) []) := op
  get _ (fun _ _ => rfl)

private theorem emit_eq (t : Term) (p : Poly4) :
    emit t p = if t.2 = 0 then p else t :: p := rfl

private theorem insert_nil (t : Term) (r : Poly4 → Poly4) :
    insert t r [] = emit t (r []) := rfl

private theorem insert_cons (t : Term) (r : Poly4 → Poly4) (b : Term) (q : Poly4) :
    insert t r (b :: q) =
      if t.1.lt b.1 then emit t (r (b :: q))
      else if t.1 = b.1 then emit (t.1, t.2 + b.2) (r q)
      else b :: insert t r q := rfl

private theorem merge_nil (q : Poly4) : merge [] q = q := rfl

private theorem merge_cons (t : Term) (p q : Poly4) :
    merge (t :: p) q = insert t (merge p) q := rfl

private theorem insert_eq (a : Term) (q : Poly4) :
    insertTerm a q = merge [a] q := rfl

private theorem add_eq (p q : Poly4) :
    add p q = merge (normalize p) (normalize q) := rfl

private theorem mul_eq (p q : Poly4) :
    mul p q = (products (normalize p) (normalize q)).foldr merge [] := rfl

private theorem scale_cons (k : Int) (m : Mono) (z : Int) (p : Poly4) :
    scaleInt k ((m, z) :: p) = emit (m, k * z) (scaleInt k p) := rfl

private theorem div_eq (p : Poly4) (k : Int) :
    divExact p k = normalize (divide p k) := rfl

/-! ### Insertion, merging and normalization -/

private theorem before_iff (a b : Mono) : Before a b ↔
    a.e0 < b.e0 ∨ a.e0 = b.e0 ∧ (a.e1 < b.e1 ∨ a.e1 = b.e1 ∧
      (a.e2 < b.e2 ∨ a.e2 = b.e2 ∧ a.e3 < b.e3)) := by
  unfold Before Mono.lt
  simp only [bne_iff_ne, ne_eq]
  split_ifs <;> simp only [decide_eq_true_eq] <;> omega

theorem Before.trans (hab : Before a b) (hbc : Before b c) : Before a c := by
  rw [before_iff] at *
  omega

private theorem before_rev (h : ¬ Before a b) (hne : a ≠ b) : Before b a := by
  cases a
  cases b
  simp only [before_iff, ne_eq, Mono.mk.injEq] at *
  omega

private theorem before_add (k : Mono) (h : Before a b) :
    Before (k.add a) (k.add b) := by
  simp only [before_iff, Mono.add] at *
  omega

theorem shape_nil : Shape d [] := ⟨.nil, by simp⟩

theorem shape_cons : Shape d (t :: p) ↔ degree t.1 = d ∧ Above t.1 p ∧ Shape d p := by
  constructor
  · rintro ⟨ho, hh⟩
    rw [List.pairwise_cons] at ho
    rw [List.forall_mem_cons] at hh
    exact ⟨hh.1, ho.1, ho.2, hh.2⟩
  · rintro ⟨hd, ha, ho, hh⟩
    exact ⟨List.pairwise_cons.mpr ⟨ha, ho⟩, List.forall_mem_cons.mpr ⟨hd, hh⟩⟩

private theorem above_cons : Above a (t :: p) ↔ Before a t.1 ∧ Above a p :=
  List.forall_mem_cons

private theorem above_emit (ht : Before a t.1) (hp : Above a p) : Above a (emit t p) := by
  rw [emit_eq]
  split
  · exact hp
  · exact above_cons.mpr ⟨ht, hp⟩

private theorem above_insert {r : Poly4 → Poly4} (ht : Before a t.1)
    (hr : ∀ q, Above a q → Above a (r q)) (hp : Above a p) : Above a (insert t r p) := by
  induction p with
  | nil => exact above_emit ht (hr _ hp)
  | cons b p ih =>
    rw [insert_cons]
    obtain ⟨hb, hq⟩ := above_cons.mp hp
    split
    · exact above_emit ht (hr _ hp)
    · split
      · exact above_emit ht (hr _ hq)
      · exact above_cons.mpr ⟨hb, ih hq⟩

private theorem above_merge (hp : Above a p) (hq : Above a q) : Above a (merge p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons t p ih =>
    obtain ⟨ht, hp'⟩ := above_cons.mp hp
    rw [merge_cons]
    exact above_insert ht (fun _ h => ih hp' h) hq

private theorem shape_emit (ht : degree t.1 = d) (ha : Above t.1 p) (hp : Shape d p) :
    Shape d (emit t p) := by
  rw [emit_eq]
  split
  · exact hp
  · exact shape_cons.mpr ⟨ht, ha, hp⟩

private theorem shape_insert {r : Poly4 → Poly4} (ht : degree t.1 = d)
    (hr : ∀ q, Shape d q → Shape d (r q))
    (ha : ∀ m, m = t.1 ∨ Before m t.1 → ∀ q, Above m q → Above m (r q))
    (hp : Shape d p) : Shape d (insert t r p) := by
  induction p with
  | nil => exact shape_emit ht (ha _ (.inl rfl) _ (by simp [Above])) (hr _ hp)
  | cons b p ih =>
    obtain ⟨hb, hab, hq⟩ := shape_cons.mp hp
    rw [insert_cons]
    split
    · rename_i h
      have hup : Above t.1 (b :: p) :=
        above_cons.mpr ⟨h, fun x hx => Before.trans h (hab x hx)⟩
      exact shape_emit ht (ha _ (.inl rfl) _ hup) (hr _ hp)
    · rename_i h
      split
      · rename_i he
        exact shape_emit ht (ha _ (.inl rfl) _ (he.symm ▸ hab)) (hr _ hq)
      · rename_i he
        have hbt := before_rev h he
        exact shape_cons.mpr ⟨hb, above_insert hbt (ha _ (.inr hbt)) hab, ih hq⟩

private theorem shape_merge (hp : Shape d p) (hq : Shape d q) : Shape d (merge p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons t p ih =>
    obtain ⟨ht, ha, hp'⟩ := shape_cons.mp hp
    rw [merge_cons]
    refine shape_insert ht (fun _ h => ih hp' h) ?_ hq
    intro m hm r hr
    apply above_merge _ hr
    rcases hm with rfl | h
    · exact ha
    · exact fun x hx => h.trans (ha x hx)

private theorem mass_emit (t : Term) (p : Poly4) : mass (emit t p) = t.2.natAbs + mass p := by
  rw [emit_eq]
  split
  · rename_i h
    simp [h]
  · rfl

private theorem mass_insert (t : Term) (r : Poly4 → Poly4) (w : Nat)
    (hr : ∀ q, mass (r q) ≤ w + mass q) (p : Poly4) :
    mass (insert t r p) ≤ t.2.natAbs + w + mass p := by
  induction p with
  | nil =>
    rw [insert_nil, mass_emit]
    have := hr []
    omega
  | cons b q ih =>
    rw [insert_cons]
    split
    · rw [mass_emit]
      have := hr (b :: q)
      omega
    · split
      · rw [mass_emit, mass]
        have := hr q
        have := Int.natAbs_add_le t.2 b.2
        dsimp only
        omega
      · rw [mass, mass]
        omega

private theorem mass_merge (p q : Poly4) : mass (merge p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [merge_nil, mass]
  | cons t p ih =>
    rw [merge_cons, mass]
    exact mass_insert t _ _ ih q

theorem shape_normalize (h : ∀ t ∈ p, degree t.1 = d) : Shape d (normalize p) := by
  induction p with
  | nil => exact shape_nil
  | cons t p ih =>
    rw [List.forall_mem_cons] at h
    change Shape d (insertTerm t (normalize p))
    rw [insert_eq]
    exact shape_merge (shape_cons.mpr ⟨h.1, by simp [Above], shape_nil⟩) (ih h.2)

theorem mass_normalize (p : Poly4) : mass (normalize p) ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih =>
    change mass (insertTerm t (normalize p)) ≤ _
    rw [insert_eq]
    exact (mass_merge _ _).trans (by simpa [mass] using ih)

theorem Shape.add (hp : Shape d p) (hq : Shape d q) : Shape d (add p q) := by
  rw [add_eq]
  exact shape_merge (shape_normalize hp.homogeneous) (shape_normalize hq.homogeneous)

theorem mass_add (p q : Poly4) : mass (add p q) ≤ mass p + mass q := by
  rw [add_eq]
  exact (mass_merge _ _).trans (Nat.add_le_add (mass_normalize _) (mass_normalize _))

/-! ### Signs, scaling and division -/

private theorem above_neg (ha : Above a p) : Above a (neg p) := by
  induction p with
  | nil => exact ha
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [neg]
    obtain ⟨h, h'⟩ := above_cons.mp ha
    exact above_cons.mpr ⟨h, ih h'⟩

theorem Shape.neg (hp : Shape d p) : Shape d (neg p) := by
  induction p with
  | nil => exact shape_nil
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [Game7.Round5.neg]
    obtain ⟨h, ha, h'⟩ := shape_cons.mp hp
    exact shape_cons.mpr ⟨h, above_neg ha, ih h'⟩

theorem mass_neg (p : Poly4) : mass (neg p) = mass p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    simp [neg, mass, ih]

private theorem above_scale (k : Int) (ha : Above a p) : Above a (scaleInt k p) := by
  induction p with
  | nil => exact ha
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [scale_cons]
    obtain ⟨h, h'⟩ := above_cons.mp ha
    exact above_emit h (ih h')

theorem Shape.scale (hp : Shape d p) (k : Int) : Shape d (scaleInt k p) := by
  induction p with
  | nil => exact shape_nil
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [scale_cons]
    obtain ⟨h, ha, h'⟩ := shape_cons.mp hp
    exact shape_emit h (above_scale k ha) (ih h')

theorem mass_scale (k : Int) (p : Poly4) : mass (scaleInt k p) = k.natAbs * mass p := by
  induction p with
  | nil => simp [scaleInt, mass]
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [scale_cons, mass_emit, ih, mass]
    simp only [Int.natAbs_mul, Nat.mul_add]

private theorem divide_cons (m : Mono) (z : Int) (p : Poly4) (k : Int) :
    divide ((m, z) :: p) k = (m, z / k) :: divide p k := rfl

theorem Shape.divExact (hp : Shape d p) (k : Int) : Shape d (divExact p k) := by
  rw [div_eq]
  apply shape_normalize
  induction p with
  | nil => exact hp.homogeneous
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [divide_cons, List.forall_mem_cons]
    obtain ⟨h, _, h'⟩ := shape_cons.mp hp
    exact ⟨h, ih h'⟩

theorem mass_div (p : Poly4) (k : Nat) (hd : ∀ t ∈ p, (k : Int) ∣ t.2) :
    k * mass (divExact p k) ≤ mass p := by
  rw [div_eq]
  refine (Nat.mul_le_mul_left k (mass_normalize _)).trans (le_of_eq ?_)
  induction p with
  | nil => exact Nat.mul_zero _
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [List.forall_mem_cons] at hd
    rw [divide_cons, mass, mass, Nat.mul_add, ih hd.2]
    have h := congrArg Int.natAbs (Int.mul_ediv_cancel' hd.1)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg (· + mass p) h

/-! ### Products and binary carries -/

private theorem shape_times (t : Term) (hq : Shape e q) :
    Shape (degree t.1 + e) (times t q) := by
  change Shape _ (q.map (fun b => (Mono.add t.1 b.1, t.2 * b.2)))
  constructor
  · rw [List.pairwise_map]
    exact hq.ordered.imp (fun h => before_add _ h)
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    rw [← hq.homogeneous b hb]
    simp only [degree, Mono.add]
    omega

private theorem mass_times (t : Term) (q : Poly4) : mass (times t q) = t.2.natAbs * mass q := by
  change mass (q.map (fun b => (Mono.add t.1 b.1, t.2 * b.2))) = _
  induction q with
  | nil => simp [mass]
  | cons b q ih => simp only [List.map_cons, mass, ih, Int.natAbs_mul, Nat.mul_add]

private theorem carry_nil (p : Poly4) : carry p [] = [p] := rfl
private theorem carry_empty (p : Poly4) (qs : List Poly4) : carry p ([] :: qs) = p :: qs := rfl
private theorem carry_full (p : Poly4) (t : Term) (q : Poly4) (qs : List Poly4) :
    carry p ((t :: q) :: qs) = [] :: carry (merge p (t :: q)) qs := rfl

private theorem shape_carry {qs : List Poly4} (hp : Shape d p) (hs : ∀ q ∈ qs, Shape d q) :
    ∀ q ∈ carry p qs, Shape d q := by
  induction qs generalizing p with
  | nil =>
    rw [carry_nil, List.forall_mem_cons]
    exact ⟨hp, by simp⟩
  | cons q qs ih =>
    rw [List.forall_mem_cons] at hs
    cases q with
    | nil =>
      rw [carry_empty, List.forall_mem_cons]
      exact ⟨hp, hs.2⟩
    | cons b q =>
      rw [carry_full, List.forall_mem_cons]
      exact ⟨shape_nil, ih (shape_merge hp hs.1) hs.2⟩

private def masses (qs : List Poly4) := (qs.map mass).sum

private theorem masses_cons (q : Poly4) (qs : List Poly4) :
    masses (q :: qs) = mass q + masses qs := by simp [masses]

private theorem masses_carry (p : Poly4) (qs : List Poly4) :
    masses (carry p qs) ≤ mass p + masses qs := by
  induction qs generalizing p with
  | nil => rw [carry_nil, masses_cons]
  | cons q qs ih =>
    cases q with
    | nil => simp only [carry_empty, masses_cons, mass, Nat.zero_add, le_refl]
    | cons b q =>
      rw [carry_full, masses_cons, show mass [] = 0 from rfl, Nat.zero_add, masses_cons]
      exact (ih _).trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (mass_merge _ _) _)

private theorem products_cons (a : Term) (p q : Poly4) :
    products (a :: p) q = carry (times a q) (products p q) := rfl

private theorem shape_products (hp : Shape d p) (hq : Shape e q) :
    ∀ r ∈ products p q, Shape (d + e) r := by
  induction p with
  | nil => change ∀ r ∈ ([] : List Poly4), Shape _ r; simp
  | cons a p ih =>
    obtain ⟨ha, _, hp'⟩ := shape_cons.mp hp
    rw [products_cons]
    refine shape_carry ?_ (ih hp')
    exact ha ▸ shape_times a hq

private theorem masses_products (p q : Poly4) : masses (products p q) ≤ mass p * mass q := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    rw [products_cons, mass, Nat.add_mul]
    apply (masses_carry _ _).trans
    rw [mass_times]
    exact Nat.add_le_add_left ih _

private theorem shape_fold {qs : List Poly4} (hs : ∀ q ∈ qs, Shape d q) :
    Shape d (qs.foldr merge []) := by
  induction qs with
  | nil => exact shape_nil
  | cons q qs ih =>
    rw [List.forall_mem_cons] at hs
    exact shape_merge hs.1 (ih hs.2)

private theorem mass_fold (qs : List Poly4) : mass (qs.foldr merge []) ≤ masses qs := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [List.foldr_cons, masses_cons]
    exact (mass_merge _ _).trans (Nat.add_le_add_left ih _)

theorem Shape.mul (hp : Shape d p) (hq : Shape e q) : Shape (d + e) (mul p q) := by
  rw [mul_eq]
  exact shape_fold (shape_products (shape_normalize hp.homogeneous)
    (shape_normalize hq.homogeneous))

theorem mass_mul (p q : Poly4) : mass (mul p q) ≤ mass p * mass q := by
  rw [mul_eq]
  exact (mass_fold _).trans ((masses_products _ _).trans
    (Nat.mul_le_mul (mass_normalize _) (mass_normalize _)))

end Game7.Round5.Packed

/-!
## A sign test by integer evaluation

For a homogeneous polynomial of degree less than r, the first three
exponents determine the fourth. In lexicographic order their base-r codes
are strictly increasing. Use each code as a digit position in base
B = 2^(w+1). The test checks the high bit of every digit simultaneously.

The proof carries the lower digits as a nonnegative prefix below the next
place value. A negative coefficient with magnitude below B/2 would set its
high bit, regardless of any coefficients at higher positions.
-/

namespace Game7.Round5.Packed

structure Ctx where
  r : Nat
  w : Nat

namespace Ctx

def half (C : Ctx) := 2 ^ C.w
def base (C : Ctx) := 2 ^ (C.w + 1)
def slot (C : Ctx) (m : Mono) := (m.e0 * C.r + m.e1) * C.r + m.e2

/-- The geometric sum places one high bit at every possible slot. -/
def mask (C : Ctx) := C.half * ((C.base ^ (C.r ^ 3) - 1) / (C.base - 1))

variable (C : Ctx)

theorem half_pos : 0 < C.half := by unfold half; positivity
theorem base_eq : C.base = C.half * 2 := pow_succ _ _
theorem base_ge : 2 ≤ C.base := by rw [base_eq]; have := C.half_pos; omega
theorem base_pos : 0 < C.base := by have := C.base_ge; omega

private theorem digit_lt {a b m : Nat} (n : Nat) (h : a < b) (hm : m < C.r) :
    a * C.r + m < b * C.r + n := by
  calc
    _ < a * C.r + C.r := Nat.add_lt_add_left hm _
    _ = (a + 1) * C.r := (Nat.succ_mul _ _).symm
    _ ≤ b * C.r + n := (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)

theorem slot_lt {m : Mono} (h : degree m < C.r) : C.slot m < C.r ^ 3 := by
  unfold degree at h
  have h1 := C.digit_lt (a := m.e0) (b := C.r) (m := m.e1) 0 (by omega) (by omega)
  have h2 := C.digit_lt (m := m.e2) 0 h1 (by omega)
  simpa only [slot, Nat.add_zero, pow_succ, pow_zero, Nat.one_mul] using h2

theorem slot_mono {m n : Mono} (h : Before m n) (he : degree m = degree n)
    (hd : degree m < C.r) : C.slot m < C.slot n := by
  have hv : m.e0 < n.e0 ∨ m.e0 = n.e0 ∧ (m.e1 < n.e1 ∨ m.e1 = n.e1 ∧ m.e2 < n.e2) := by
    unfold degree at he
    rw [before_iff] at h
    omega
  unfold degree at hd
  unfold slot
  rcases hv with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩
  · exact C.digit_lt _ (C.digit_lt _ h0 (by omega)) (by omega)
  · rw [h0]
    exact C.digit_lt _ (Nat.add_lt_add_left h1 _) (by omega)
  · rw [h0, h1]
    exact Nat.add_lt_add_left h2 _

/-- Integer evaluation, presented as a sum of powers indexed by slots. -/
def encode (C : Ctx) : Poly4 → Int
  | [] => 0
  | t :: p => t.2 * (C.base : Int) ^ C.slot t.1 + C.encode p

/-- The same evaluation point as a vector for the real-valued lemmas. -/
noncomputable def point (C : Ctx) : Fin 4 → ℝ :=
  ![(C.base : ℝ) ^ (C.r * C.r), (C.base : ℝ) ^ C.r, (C.base : ℝ), 1]

private theorem point_mono (m : Mono) :
    m.eval C.point = (C.base : ℝ) ^ C.slot m := by
  change ((C.base : ℝ) ^ (C.r * C.r)) ^ m.e0 * ((C.base : ℝ) ^ C.r) ^ m.e1 *
    (C.base : ℝ) ^ m.e2 * 1 ^ m.e3 = _
  rw [one_pow, mul_one, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  unfold slot
  ring

theorem eval_point (p : Poly4) : evalPoly4 p C.point = (C.encode p : ℝ) := by
  induction p with
  | nil => simp [evalPoly4, encode]
  | cons t p ih =>
    rw [evalPoly4_cons, termEval, C.point_mono, ih, encode]
    push_cast
    rfl

private theorem geom_digit {i n : Nat} (h : i < n) :
    (∑ k ∈ Finset.range n, C.base ^ k) / C.base ^ i % 2 = 1 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_zero, Nat.div_one, geom_sum_succ, C.base_eq, Nat.mul_right_comm, Nat.mul_comm _ 2,
        Nat.mul_add_mod]
      decide
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, geom_sum_succ, Nat.mul_add_div C.base_pos,
        Nat.div_eq_of_lt (show 1 < C.base from C.base_ge), Nat.add_zero]
      exact ih (by omega)

private theorem mask_bit {i : Nat} (hi : i < C.r ^ 3) :
    C.mask.testBit (C.w + (C.w + 1) * i) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_add, pow_mul]
  change C.mask / (C.half * C.base ^ i) % 2 = 1
  rw [mask, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ C.half_pos,
    ← Nat.geomSum_eq C.base_ge]
  exact C.geom_digit hi

theorem digit_lt_half {x : Nat} (hx : x &&& C.mask = 0) {i : Nat} (hi : i < C.r ^ 3) :
    x % C.base ^ (i + 1) < C.base ^ i * C.half := by
  have ht := congrArg (fun n : Nat => n.testBit (C.w + (C.w + 1) * i)) hx
  rw [Nat.testBit_and, C.mask_bit hi, Bool.and_true,
    Nat.testBit_lt_two_pow (x := 0) (i := C.w + (C.w + 1) * i) (by positivity),
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, pow_add, pow_mul] at ht
  change x / (C.half * C.base ^ i) % 2 ≠ 1 at ht
  rw [Nat.mul_comm] at ht
  have hp := Nat.mul_pos (Nat.pow_pos (n := i) C.base_pos) C.half_pos
  have hpow : C.base ^ (i + 1) = C.base ^ i * C.half * 2 := by
    rw [pow_succ, Nat.mul_assoc, ← C.base_eq]
  have hb : x % C.base ^ (i + 1) / (C.base ^ i * C.half) < 1 := by
    rw [hpow, Nat.mod_mul_right_div_self]
    omega
  simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul hp).mp hb

/-- At place value `m`, the accumulated lower digits `r` are smaller than
`m`. All higher digits are multiples of `m * (h * 2)`. If `a` were negative,
the residue would be at least `m * h`, contradicting the bit test. -/
private theorem signed_step {x m h r a : Int} (hm : 0 < m)
    (hr : 0 ≤ r) (hr' : r < m) (ha : |a| < h)
    (hd : m * (h * 2) ∣ x - (r + a * m))
    (hx : x % (m * (h * 2)) < m * h) :
    0 ≤ a ∧ 0 ≤ r + a * m ∧ r + a * m < m * (h * 2) := by
  obtain ⟨hal, hau⟩ := abs_lt.mp ha
  have hlo : -(m * h) < r + a * m := by nlinarith
  have upper : r + a * m < m * h := by
    have hh' : a + 1 ≤ h := by omega
    nlinarith
  have hlo' : 0 ≤ r + a * m := by
    by_contra! hn
    obtain ⟨q, hq⟩ := hd
    have hq' : x = (r + a * m + m * (h * 2)) + m * (h * 2) * (q - 1) := by
      linear_combination hq
    rw [hq', Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by nlinarith) (by nlinarith)] at hx
    nlinarith
  refine ⟨?_, hlo', by nlinarith⟩
  by_contra! hn
  have : a ≤ -1 := by omega
  nlinarith

variable {C : Ctx} {p : Poly4} {d s : Nat}

private theorem encode_dvd (i : Nat) (hp : ∀ t ∈ p, i ≤ C.slot t.1) :
    (C.base : Int) ^ i ∣ C.encode p := by
  induction p with
  | nil => exact dvd_zero _
  | cons t p ih =>
    rw [List.forall_mem_cons] at hp
    rw [encode]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ hp.1) _) (ih hp.2)

private theorem read_digits {x : Int} (hx : 0 ≤ x) (hm : x.toNat &&& C.mask = 0)
    (hs : 0 < s) (hd : d < C.r) (hp : Shape d p) (hw : s * mass p < C.half)
    (r : Int) (hr : 0 ≤ r) (hr' : ∀ t ∈ p, r < (C.base : Int) ^ C.slot t.1)
    (he : x = r + s * C.encode p) : allNonneg p = true := by
  induction p generalizing r with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨ht, ha, hq⟩ := shape_cons.mp hp
    have hs' : (0 : Int) < s := by exact_mod_cast hs
    have hb : (0 : Int) < C.base := by exact_mod_cast C.base_pos
    have hi := C.slot_lt (m := t.1) (ht ▸ hd)
    let i := C.slot t.1
    have hrest : ∀ u ∈ p, i + 1 ≤ C.slot u.1 := fun u hu =>
      C.slot_mono (ha u hu) (ht.trans (hq.homogeneous u hu).symm) (ht ▸ hd)
    have hx' := C.digit_lt_half hm hi
    have hx'' : x % ((C.base : Int) ^ i * ((C.half : Int) * 2)) <
        (C.base : Int) ^ i * C.half := by
      have : (↑(x.toNat % C.base ^ (i + 1)) : Int) < ↑(C.base ^ i * C.half) :=
        Int.ofNat_lt.mpr hx'
      rw [Int.natCast_emod, Int.toNat_of_nonneg hx, Int.natCast_pow, pow_succ,
        Int.natCast_mul, Int.natCast_pow] at this
      exact this
    rw [mass, Nat.mul_add] at hw
    have habs : |(s : Int) * t.2| < C.half := by
      rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
      exact Int.ofNat_lt.mpr (by omega)
    rw [List.forall_mem_cons] at hr'
    have hdvd : (C.base : Int) ^ i * ((C.half : Int) * 2) ∣
        x - (r + (s : Int) * t.2 * (C.base : Int) ^ i) := by
      have hpow : (C.base : Int) ^ i * ((C.half : Int) * 2) = (C.base : Int) ^ (i + 1) := by
        rw [pow_succ]
        congr 1
      rw [hpow, he, encode]
      convert dvd_mul_of_dvd_right (encode_dvd (C := C) (i + 1) hrest) (s : Int) using 1
      dsimp only [i]
      ring
    obtain ⟨htn, hrn, hru⟩ := signed_step (pow_pos hb i)
      hr hr'.1 habs hdvd hx''
    have hnon := nonneg_of_mul_nonneg_right htn hs'
    change (decide (0 ≤ t.2) && allNonneg p) = true
    rw [Bool.and_eq_true_iff, decide_eq_true_eq]
    refine ⟨hnon, ih hq (by omega) _ hrn ?_ ?_⟩
    · intro u hu
      have hh := pow_le_pow_right₀ (show (1 : Int) ≤ C.base by omega) (hrest u hu)
      rw [pow_succ] at hh
      have hb' : (C.base : Int) = (C.half : Int) * 2 := by exact_mod_cast C.base_eq
      exact hru.trans_le (by rwa [← hb'])
    · rw [he, encode]
      dsimp only [i]
      ring

theorem nonneg_of_mask {x : Int} (hx : 0 ≤ x) (hm : x.toNat &&& C.mask = 0)
    (hs : 0 < s) (hd : d < C.r) (hp : Shape d p) (hw : s * mass p < C.half)
    (he : x = s * C.encode p) : allNonneg p = true := by
  have hb : (0 : Int) < C.base := by exact_mod_cast C.base_pos
  exact read_digits hx hm hs hd hp hw 0 le_rfl (fun _ _ => pow_pos hb _) (by simpa using he)

end Ctx

end Game7.Round5.Packed

/-!
## Arithmetic on packed values

A value stores one integer evaluation and a bound on the sum of absolute
coefficients. The relation `Holds` includes a positive integer scale. This
allows the original checker's exact common division to remain implicit in
the packed calculation.
-/

namespace Game7.Round5.Packed

structure Value where
  z : Int
  bound : Nat

namespace Value

instance : Zero Value := ⟨⟨0, 0⟩⟩
instance : Add Value := ⟨fun x y => ⟨x.z + y.z, x.bound + y.bound⟩⟩
instance : Neg Value := ⟨fun x => ⟨-x.z, x.bound⟩⟩
instance : Sub Value := ⟨fun x y => x + -y⟩
instance : Mul Value := ⟨fun x y => ⟨x.z * y.z, x.bound * y.bound⟩⟩

def scale (k : Int) (x : Value) : Value := ⟨k * x.z, k.natAbs * x.bound⟩

def nonneg (C : Ctx) (d : Nat) (x : Value) : Bool :=
  decide (d < C.r) && decide (x.bound < C.half) &&
    decide (0 ≤ x.z) && (x.z.toNat &&& C.mask == 0)

def zero (C : Ctx) (d : Nat) (x : Value) : Bool :=
  decide (d < C.r) && decide (x.bound < C.half) && (x.z == 0)

end Value

structure Holds (C : Ctx) (s d : Nat) (p : Poly4) (v : Value) : Prop where
  pos : 0 < s
  shape : Shape d p
  size : s * mass p ≤ v.bound
  eval : (v.z : ℝ) = (s : ℝ) * evalPoly4 p C.point

namespace Holds

variable {C : Ctx} {s t d e : Nat} {p q : Poly4} {v u : Value}

theorem nil (hs : 0 < s) : Holds C s d [] 0 :=
  ⟨hs, shape_nil, by change s * 0 ≤ 0; simp,
    by change ((0 : Int) : ℝ) = _; simp [evalPoly4]⟩

theorem add (hp : Holds C s d p v) (hq : Holds C s d q u) : Holds C s d (add p q) (v + u) := by
  refine ⟨hp.pos, hp.shape.add hq.shape, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left s (mass_add _ _)).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add hp.size hq.size
  · change ((v.z + u.z : Int) : ℝ) = _
    rw [Int.cast_add, hp.eval, hq.eval, evalPoly4_add, mul_add]

theorem neg (hp : Holds C s d p v) : Holds C s d (neg p) (-v) := by
  refine ⟨hp.pos, hp.shape.neg, ?_, ?_⟩
  · rw [mass_neg]
    exact hp.size
  · change ((-v.z : Int) : ℝ) = _
    rw [Int.cast_neg, hp.eval, evalPoly4_neg, mul_neg]

theorem sub (hp : Holds C s d p v) (hq : Holds C s d q u) : Holds C s d (sub p q) (v - u) :=
  hp.add hq.neg

theorem scale (hp : Holds C s d p v) (k : Int) :
    Holds C s d (scaleInt k p) (v.scale k) := by
  refine ⟨hp.pos, hp.shape.scale k, ?_, ?_⟩
  · rw [mass_scale, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hp.size
  · change ((k * v.z : Int) : ℝ) = _
    rw [Int.cast_mul, hp.eval, evalPoly4_scale, mul_left_comm]

theorem product (hp : Holds C s d p v) (hq : Holds C t e q u) :
    Holds C (s * t) (d + e) (mul p q) (v * u) := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, hp.shape.mul hq.shape, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left _ (mass_mul _ _)).trans
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul hp.size hq.size
  · change ((v.z * u.z : Int) : ℝ) = _
    rw [Int.cast_mul, hp.eval, hq.eval, evalPoly4_mul, Nat.cast_mul, mul_mul_mul_comm]

theorem mul (hp : Holds C s d p v) (hq : Holds C 1 e q u) :
    Holds C s (d + e) (mul p q) (v * u) := by
  simpa only [Nat.mul_one] using hp.product hq

theorem left (hp : Holds C 1 e p v) (hq : Holds C s d q u) :
    Holds C s (d + e) (Game7.Round5.mul p q) (v * u) := by
  simpa only [Nat.one_mul, Nat.add_comm e d] using hp.product hq

theorem divide (hp : Holds C 1 d p v) {k : Nat} (hk : 0 < k)
    (hd : ∀ x ∈ p, (k : Int) ∣ x.2) : Holds C k d (divExact p k) v := by
  refine ⟨hk, hp.shape.divExact k, (mass_div _ _ hd).trans ?_, ?_⟩
  · simpa only [one_mul] using hp.size
  · have h := evalPoly4_divExact p k (by omega) hd C.point
    simpa only [Int.cast_natCast, hp.eval, Nat.cast_one, one_mul] using h.symm

theorem code (hp : Holds C s d p v) : v.z = s * C.encode p := by
  apply Int.cast_injective (α := ℝ)
  rw [hp.eval, C.eval_point, Int.cast_mul, Int.cast_natCast]

theorem nonneg (hp : Holds C s d p v) (h : v.nonneg C d = true) :
    allNonneg p = true := by
  simp only [Value.nonneg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Ctx.nonneg_of_mask h.1.2 h.2 hp.pos h.1.1.1 hp.shape (hp.size.trans_lt h.1.1.2) hp.code

private theorem both_signs (h : allNonneg p = true) (hn : allNonneg (Game7.Round5.neg p) = true) :
    isZero p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨m, z⟩
    rw [Game7.Round5.neg] at hn
    change (decide (0 ≤ z) && allNonneg p) = true at h
    change (decide (0 ≤ -z) && allNonneg (Game7.Round5.neg p)) = true at hn
    change (z == 0 && isZero p) = true
    rw [Bool.and_eq_true_iff, decide_eq_true_eq] at h hn
    rw [Bool.and_eq_true_iff, beq_iff_eq]
    exact ⟨by omega, ih h.2 hn.2⟩

theorem zero (hp : Holds C s d p v) (h : v.zero C d = true) : isZero p = true := by
  simp only [Value.zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  apply both_signs
  · apply hp.nonneg
    simp [Value.nonneg, h.1.1, h.1.2, h.2]
  · apply hp.neg.nonneg
    change (Value.nonneg C d ⟨-v.z, v.bound⟩) = true
    simp [Value.nonneg, h.1.1, h.1.2, h.2]

theorem zero_of_all (hp : Holds C s d p v) (hz : ∀ x ∈ p, x.2 = 0) : v.z = 0 := by
  have h : C.encode p = 0 := by
    clear hp
    induction p with
    | nil => rfl
    | cons x p ih =>
      rw [List.forall_mem_cons] at hz
      rw [Ctx.encode, hz.1, ih hz.2, zero_mul, zero_add]
  rw [hp.code, h, mul_zero]

end Holds

def readLinear (C : Ctx) (c : Cell) (i : Fin 4) : Value :=
  let p := [(Mono.basis 0, c.v 0 i), (Mono.basis 1, c.v 1 i),
            (Mono.basis 2, c.v 2 i), (Mono.basis 3, c.v 3 i)]
  ⟨C.encode p, mass p⟩

theorem holds_linear (C : Ctx) (c : Cell) (i : Fin 4) :
    Holds C 1 1 (c.toPoly i) (readLinear C c i) := by
  unfold Cell.toPoly readLinear
  refine ⟨Nat.one_pos, shape_normalize ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [one_mul]
    exact mass_normalize _
  · rw [Nat.cast_one, one_mul, evalPoly4_normalize, C.eval_point]

end Game7.Round5.Packed

/-!
## Computing the exterior rows at one packed evaluation point

`FormsHolds` and `RowHolds` relate the packed values to every component of
the sparse forms and rows in the original verifier. They also record the
degrees used when rows of different degrees are combined.
-/

namespace Game7.Round5.Packed

local infixr:73 " •ᵥ " => Value.scale

structure VForms where
  half : Value
  N : Value
  a : Value
  b : Value
  c : Value
  d : Value
  r : Value
  y : Value
  y0 : Value
  e : Value
  P : Value
  R : Value
  cost : Value

def VForms.make (indep large : Bool) (half b c e : Value) : VForms :=
  let N := 2 •ᵥ half
  let a := N - b - c
  ⟨half, N, a, b, c, N - c, half - c, c - e, if large then 0 else half - a,
    e, if indep then a else b, if indep then b else a, CD_ext •ᵥ (N * N)⟩

def forms (C : Ctx) (cell : Cell) (indep large : Bool) : VForms :=
  let u := readLinear C cell 0
  let v := readLinear C cell 1
  let w := readLinear C cell 2
  let t := readLinear C cell 3
  let half := u + v + w + t
  if large then VForms.make indep large half u (v + w) w
  else VForms.make indep large half (u + v) (v + w + t) t

structure VRow where
  deg : Nat
  L : Value
  G : Value
  H : Value
  Z : Value

namespace VRow

def plus (u v : VRow) : VRow :=
  ⟨u.deg, u.L + v.L, u.G + v.G, u.H + v.H, u.Z + v.Z⟩

def times (u : VRow) (p : Value) (d : Nat) : VRow :=
  ⟨u.deg + d, u.L * p, u.G * p, u.H * p, u.Z * p⟩

def scale (u : VRow) (k : Int) : VRow :=
  ⟨u.deg, k •ᵥ u.L, k •ᵥ u.G, k •ᵥ u.H, k •ᵥ u.Z⟩

def shift (u : VRow) (f : Value) : VRow :=
  {u with L := u.L + f, Z := u.Z - 4 •ᵥ f}

def zeroEnd (u : VRow) : VRow := {u with Z := 0}

def thirdEnd (u : VRow) : VRow :=
  ⟨u.deg, 3 •ᵥ u.L + u.Z, 3 •ᵥ u.G, 3 •ᵥ u.H, 0⟩

end VRow

namespace VForms

/-- Homogenized χ, with the marked independent side selected by the low bit. -/
def chiPoly (indep : Bool) (x t : Value) : Value :=
  let q := if indep then t else x
  q * q

def density (f : VForms) : VRow :=
  ⟨2, D_ext •ᵥ (f.d * f.c) - 4 •ᵥ f.cost,
    D_ext •ᵥ (f.R * f.R), D_ext •ᵥ (f.a * f.b), (-D_ext) •ᵥ (f.c * f.c)⟩

def left (f : VForms) (indep : Bool) (q : Value) : VRow :=
  let m := f.half - q
  ⟨2, D_ext •ᵥ (m * q) - f.cost, D_ext •ᵥ (chiPoly indep m 0), 0,
    D_ext •ᵥ (q * q)⟩

def right (f : VForms) (indep : Bool) (q : Value) : VRow :=
  let n := f.a - (f.half - q)
  let e := f.c - q
  ⟨2, D_ext •ᵥ ((n + f.b) * e) - f.cost, D_ext •ᵥ (chiPoly indep n f.b),
    D_ext •ᵥ (n * f.b), D_ext •ᵥ (e * (e - 2 •ᵥ f.c))⟩

def other (f : VForms) (indep : Bool) : VRow :=
  ⟨3, f.b * (D_ext •ᵥ (f.r * f.c) - f.cost),
    D_ext •ᵥ (f.b * chiPoly indep 0 f.r), 0,
    D_ext •ᵥ (f.c * f.c * (f.b - 2 •ᵥ f.r))⟩

def initial (f : VForms) (indep : Bool) : VRow :=
  let u := f.right indep f.y0
  {u with L := u.L + D_ext •ᵥ ((f.half - f.y0) * (f.c - f.y0))}

def base (f : VForms) (indep : Bool) : Nat → VRow
  | 0 => f.density
  | 1 => f.left indep f.y
  | 2 => f.left indep f.c
  | 3 => ((f.left indep f.y).times f.e 1).plus ((f.right indep f.y).times f.y 1)
  | 4 => ((f.left indep f.y).times ((f.half - f.y0) * (f.c - f.y0)) 2).plus
      ((f.right indep f.y0).times ((f.half - f.y) * f.y) 2)
  | 5 => ((f.left indep f.c).times ((f.half - f.y) * f.e) 2).plus
      ((f.right indep f.y).times (f.r * f.c) 2)
  | 6 => ((f.left indep f.c).times ((f.half - f.y0) * (f.c - f.y0)) 2).plus
      ((f.right indep f.y0).times (f.r * f.c) 2)
  | 7 => ((f.left indep f.y).times (f.a * f.r * f.c) 3).plus
      ((f.other indep).times ((f.half - f.y) * f.y) 2)
  | 8 => ((f.left indep f.c).times (f.a * f.r * f.c) 3).plus
      ((f.other indep).times (f.r * f.c) 2)
  | _ => f.initial indep

def kappa (f : VForms) : Nat → Value
  | 0 => f.c
  | 1 | 2 => 0
  | 3 => f.e * f.y
  | 4 => (f.half - f.y) * f.y * (f.c - f.y0)
  | 5 => f.r * f.c * f.e
  | 6 => f.r * f.c * (f.c - f.y0)
  | 7 => (f.half - f.y) * f.y * (f.r * f.c)
  | 8 => f.r * f.c * (f.r * f.c)
  | _ => f.c - f.y0

def domain (f : VForms) : Value := f.N - 3 •ᵥ f.c

def row (f : VForms) (indep : Bool) (idx : Nat) : VRow :=
  let j := idx % 10
  let u := f.base indep j
  if idx < 10 then u
  else u.shift ((D_ext / 3) •ᵥ (f.kappa j * f.domain))

end VForms

structure FormsHolds (C : Ctx) (f : Forms) (v : VForms) : Prop where
  half : Holds C 1 1 f.half v.half
  N : Holds C 1 1 f.N v.N
  a : Holds C 1 1 f.a v.a
  b : Holds C 1 1 f.b v.b
  c : Holds C 1 1 f.c v.c
  d : Holds C 1 1 f.d v.d
  r : Holds C 1 1 f.r v.r
  y : Holds C 1 1 f.y v.y
  y0 : Holds C 1 1 f.y0 v.y0
  e : Holds C 1 1 f.e v.e
  P : Holds C 1 1 f.P v.P
  R : Holds C 1 1 f.R v.R
  cost : Holds C 1 2 f.cost v.cost

structure RowHolds (C : Ctx) (s : Nat) (u : PolyRow) (v : VRow) : Prop where
  deg : u.deg = v.deg
  L : Holds C s u.deg u.L v.L
  G : Holds C s u.deg u.G v.G
  H : Holds C s u.deg u.H v.H
  Z : Holds C s u.deg u.Z v.Z

variable {C : Ctx} {s d : Nat} {p : Poly4} {x : Value}

namespace RowHolds

variable {u w : PolyRow} {v z : VRow}

theorem plus (hu : RowHolds C s u v) (hw : RowHolds C s w z) (he : u.deg = w.deg) :
    RowHolds C s (u.plus w) (v.plus z) :=
  ⟨hu.deg, hu.L.add (he.symm ▸ hw.L), hu.G.add (he.symm ▸ hw.G),
    hu.H.add (he.symm ▸ hw.H), hu.Z.add (he.symm ▸ hw.Z)⟩

theorem times (hu : RowHolds C s u v) (hp : Holds C 1 d p x) :
    RowHolds C s (u.times p d) (v.times x d) :=
  ⟨congrArg (· + d) hu.deg, hu.L.mul hp, hu.G.mul hp, hu.H.mul hp, hu.Z.mul hp⟩

theorem scale (hu : RowHolds C s u v) (k : Int) : RowHolds C s (u.scale k) (v.scale k) :=
  ⟨hu.deg, hu.L.scale k, hu.G.scale k, hu.H.scale k, hu.Z.scale k⟩

theorem shift (hu : RowHolds C s u v) (hp : Holds C s u.deg p x) :
    RowHolds C s (u.shift p) (v.shift x) :=
  ⟨hu.deg, hu.L.add hp, hu.G, hu.H, hu.Z.sub (hp.scale 4)⟩

theorem zeroEnd (hu : RowHolds C s u v) : RowHolds C s u.zeroEnd v.zeroEnd :=
  ⟨hu.deg, hu.L, hu.G, hu.H, Holds.nil hu.Z.pos⟩

theorem thirdEnd (hu : RowHolds C s u v) : RowHolds C s u.thirdEnd v.thirdEnd :=
  ⟨hu.deg, (hu.L.scale 3).add hu.Z, hu.G.scale 3, hu.H.scale 3, Holds.nil hu.Z.pos⟩

/-- Retain the packed values and multiply their interpretation by the
common positive divisor of the unnormalized row. -/
theorem primitive (hu : RowHolds C 1 u v) : RowHolds C (primitiveScale u.coeffs) u.primitive v := by
  have hd (r : Poly4) (h : ∀ t ∈ r, t ∈ u.coeffs) :
      ∀ t ∈ r, (primitiveScale u.coeffs : Int) ∣ t.2 :=
    fun t ht => primitiveScale_dvd _ _ (h t ht)
  have hk := primitiveScale_pos u.coeffs
  exact ⟨hu.deg, hu.L.divide hk (hd _ (by intro t ht; simp [PolyRow.coeffs, ht])),
    hu.G.divide hk (hd _ (by intro t ht; simp [PolyRow.coeffs, ht])),
    hu.H.divide hk (hd _ (by intro t ht; simp [PolyRow.coeffs, ht])),
    hu.Z.divide hk (hd _ (by intro t ht; simp [PolyRow.coeffs, ht]))⟩

end RowHolds

namespace FormsHolds

variable {f : Forms} {v : VForms}

private theorem make (i l : Bool) {b c e : Poly4} {B D E : Value}
    (hh : Holds C 1 1 p x) (hb : Holds C 1 1 b B)
    (hc : Holds C 1 1 c D) (he : Holds C 1 1 e E) :
    FormsHolds C (Forms.make i l p b c e) (VForms.make i l x B D E) := by
  have hn := hh.scale 2
  have ha := (hn.sub hb).sub hc
  refine ⟨hh, hn, ha, hb, hc, hn.sub hc, hh.sub hc, hc.sub he, ?_, he, ?_, ?_,
    (hn.mul hn).scale CD_ext⟩
  · cases l
    · exact hh.sub ha
    · exact Holds.nil Nat.one_pos
  · cases i
    · exact hb
    · exact ha
  · cases i
    · exact ha
    · exact hb

theorem cell (C : Ctx) (c : Cell) (i l : Bool) :
    FormsHolds C (c.forms i l) (forms C c i l) := by
  have hu := holds_linear C c 0
  have hv := holds_linear C c 1
  have hw := holds_linear C c 2
  have ht := holds_linear C c 3
  have hh := ((hu.add hv).add hw).add ht
  cases l
  · exact make i false hh (hu.add hv) ((hv.add hw).add ht) ht
  · exact make i true hh hu (hv.add hw) hw

private theorem chi (i : Bool) {q : Poly4} {y : Value}
    (hp : Holds C 1 1 p x) (hq : Holds C 1 1 q y) :
    Holds C 1 2 (Forms.chiPoly i p q) (VForms.chiPoly i x y) := by
  cases i
  · exact hp.mul hp
  · exact hq.mul hq

private theorem density (h : FormsHolds C f v) : RowHolds C 1 f.density v.density :=
  ⟨rfl, ((h.d.mul h.c).scale D_ext).sub (h.cost.scale 4),
    (h.R.mul h.R).scale D_ext, (h.a.mul h.b).scale D_ext, (h.c.mul h.c).scale (-D_ext)⟩

private theorem left (h : FormsHolds C f v) (i : Bool) (hp : Holds C 1 1 p x) :
    RowHolds C 1 (f.left i p) (v.left i x) := by
  have hm := h.half.sub hp
  exact ⟨rfl, ((hm.mul hp).scale D_ext).sub h.cost,
    (chi i hm (.nil Nat.one_pos)).scale D_ext, .nil Nat.one_pos, (hp.mul hp).scale D_ext⟩

private theorem right (h : FormsHolds C f v) (i : Bool) (hp : Holds C 1 1 p x) :
    RowHolds C 1 (f.right i p) (v.right i x) := by
  have hn := h.a.sub (h.half.sub hp)
  have he := h.c.sub hp
  exact ⟨rfl, (((hn.add h.b).mul he).scale D_ext).sub h.cost,
    (chi i hn h.b).scale D_ext, (hn.mul h.b).scale D_ext,
    (he.mul (he.sub (h.c.scale 2))).scale D_ext⟩

private theorem other (h : FormsHolds C f v) (i : Bool) :
    RowHolds C 1 (f.other i) (v.other i) :=
  ⟨rfl, h.b.mul (((h.r.mul h.c).scale D_ext).sub h.cost),
    (h.b.mul (chi i (.nil Nat.one_pos) h.r)).scale D_ext, .nil Nat.one_pos,
    ((h.c.mul h.c).mul (h.b.sub (h.r.scale 2))).scale D_ext⟩

private theorem initial (h : FormsHolds C f v) (i : Bool) :
    RowHolds C 1 (f.initial i) (v.initial i) := by
  have hu := h.right i h.y0
  exact ⟨hu.deg, hu.L.add (((h.half.sub h.y0).mul (h.c.sub h.y0)).scale D_ext),
    hu.G, hu.H, hu.Z⟩

private theorem base (h : FormsHolds C f v) (i : Bool) (j : Nat) (hj : j < 10) :
    RowHolds C 1 (f.base i j) (v.base i j) := by
  have hm := h.half.sub h.y
  have hm₀ := h.half.sub h.y0
  have he₀ := h.c.sub h.y0
  have hr := h.r.mul h.c
  interval_cases j
  · exact h.density
  · exact h.left i h.y
  · exact h.left i h.c
  · exact ((h.left i h.y).times h.e).plus ((h.right i h.y).times h.y) rfl
  · exact ((h.left i h.y).times (hm₀.mul he₀)).plus ((h.right i h.y0).times (hm.mul h.y)) rfl
  · exact ((h.left i h.c).times (hm.mul h.e)).plus ((h.right i h.y).times hr) rfl
  · exact ((h.left i h.c).times (hm₀.mul he₀)).plus ((h.right i h.y0).times hr) rfl
  · exact ((h.left i h.y).times ((h.a.mul h.r).mul h.c)).plus ((h.other i).times (hm.mul h.y)) rfl
  · exact ((h.left i h.c).times ((h.a.mul h.r).mul h.c)).plus ((h.other i).times hr) rfl
  · exact h.initial i

theorem domain (h : FormsHolds C f v) : Holds C 1 1 f.domain v.domain :=
  h.N.sub (h.c.scale 3)

private theorem correction (h : FormsHolds C f v) (i : Bool) (j : Nat) (hj : j < 10) :
    Holds C 1 (f.base i j).deg (mul (f.kappa j) f.domain) (v.kappa j * v.domain) := by
  have he₀ := h.c.sub h.y0
  have hm := (h.half.sub h.y).mul h.y
  have hr := h.r.mul h.c
  have hz : Holds C 1 1 [] 0 := .nil Nat.one_pos
  interval_cases j
  · exact h.c.mul h.domain
  · exact hz.mul h.domain
  · exact hz.mul h.domain
  · exact (h.e.mul h.y).mul h.domain
  · exact (hm.mul he₀).mul h.domain
  · exact (hr.mul h.e).mul h.domain
  · exact (hr.mul he₀).mul h.domain
  · exact (hm.mul hr).mul h.domain
  · exact (hr.mul hr).mul h.domain
  · exact he₀.mul h.domain

theorem row (h : FormsHolds C f v) (i : Bool) (idx : Nat) :
    RowHolds C 1 (f.row i idx) (v.row i idx) := by
  have hj := Nat.mod_lt idx (show 0 < 10 by decide)
  have hb := h.base i _ hj
  simp only [Forms.row, VForms.row]
  split
  · exact hb
  · exact hb.shift ((h.correction i _ hj).scale _)

end FormsHolds

def VRow.raiseBy (N : Value) : Nat → VRow → VRow
  | 0, u => u
  | k + 1, u => VRow.raiseBy N k (u.times N 1)

def mix (N : Value) (u v : VRow) (code : Int) : VRow :=
  let a := VRow.raiseBy N (v.deg - u.deg) u
  let b := VRow.raiseBy N (u.deg - v.deg) v
  (a.scale (weights code).1).plus (b.scale (weights code).2)

namespace RowHolds

variable {u w : PolyRow} {v z : VRow}

private theorem raised (hu : RowHolds C 1 u v) (hn : Holds C 1 1 p x) (k : Nat) :
    RowHolds C 1 (PolyRow.raiseBy p k u) (VRow.raiseBy x k v) := by
  induction k generalizing u v with
  | zero => exact hu
  | succ k ih => exact ih (hu.times hn)

private theorem raised_deg (p : Poly4) (k : Nat) (u : PolyRow) :
    (PolyRow.raiseBy p k u).deg = u.deg + k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [PolyRow.raiseBy, ih]
    change u.deg + 1 + k = _
    omega

theorem mixed (hu : RowHolds C 1 u v) (hw : RowHolds C 1 w z) (hn : Holds C 1 1 p x)
    (code : Int) : RowHolds C 1 (mixRows p u w code) (mix x v z code) := by
  simp only [mixRows, mix, ← hu.deg, ← hw.deg]
  apply RowHolds.plus ((hu.raised hn _).scale _) ((hw.raised hn _).scale _)
  simp only [PolyRow.scale, raised_deg]
  omega

theorem gcd_pos (hu : RowHolds C 1 u v)
    (h : (v.L.z != 0 || v.G.z != 0 || v.H.z != 0 || v.Z.z != 0) = true) :
    0 < polyGcd u.coeffs := by
  by_contra! hz
  have hzero : ∀ a ∈ u.coeffs, a.2 = 0 := by
    intro a ha
    have hd := polyGcd_dvd _ a ha
    rw [show polyGcd u.coeffs = 0 by omega, zero_dvd_iff] at hd
    omega
  simp only [PolyRow.coeffs, List.forall_mem_append] at hzero
  simp [hu.L.zero_of_all hzero.1.1.1, hu.G.zero_of_all hzero.1.1.2,
    hu.H.zero_of_all hzero.1.2, hu.Z.zero_of_all hzero.2] at h

end RowHolds

end Game7.Round5.Packed

/-!
## Packed checks for ordinary leaves

The accelerated test has a one-way correctness theorem. It can only certify
an ordinary leaf if the original sparse checker accepts that same rule in
that same cell. It retains the original admissibility and strictness tests.
-/

namespace Game7.Round5.Packed

local infixr:73 " •ᵥ " => Value.scale

structure Ellipse where
  A : Value
  B : Value
  E : Value
  M : Value
  K : Value

namespace Ellipse

def one (f : VForms) : Ellipse :=
  let pr := f.P * f.R
  let A := 4 •ᵥ (f.R * f.R)
  ⟨A, 2 •ᵥ pr, f.P * (f.P + f.R), 4 •ᵥ pr, A * pr⟩

def half (f : VForms) : Ellipse :=
  let pr := f.P * f.R
  let rr := f.R * f.R
  let A := 36 •ᵥ rr
  ⟨A, 12 •ᵥ pr, 4 •ᵥ (f.P * f.P) + 8 •ᵥ pr, 24 •ᵥ pr - rr, 8 •ᵥ (A * pr)⟩

def test (q : Ellipse) (C : Ctx) (tangent : Bool) (d : Nat) (G H t : Value) : Bool :=
  let line := q.E * G - q.M * H
  if tangent then (-line).nonneg C (d + 2)
  else
    let md := q.E * (q.B - q.M) * G - (q.A * q.E - q.B * q.M) * H
    let prod := q.K * t
    (2 •ᵥ prod - md).nonneg C (d + 4) &&
      (4 •ᵥ ((prod - md) * t) - line * line).nonneg C (d + 4 + d)

end Ellipse

structure EllipseHolds (C : Ctx) (q : EllipsePoly) (v : Ellipse) : Prop where
  A : Holds C 1 2 q.A v.A
  B : Holds C 1 2 q.B v.B
  E : Holds C 1 2 q.E v.E
  M : Holds C 1 2 q.M v.M
  K : Holds C 1 4 q.K v.K

variable {C : Ctx} {s d : Nat} {f : Forms} {b : VForms} {u : PolyRow} {v : VRow}

theorem FormsHolds.one (h : FormsHolds C f b) : EllipseHolds C (.one f) (.one b) := by
  have pr := h.P.mul h.R
  have a := (h.R.mul h.R).scale 4
  exact ⟨a, pr.scale 2, h.P.mul (h.P.add h.R), pr.scale 4, a.mul pr⟩

theorem FormsHolds.halfEllipse (h : FormsHolds C f b) :
    EllipseHolds C (.half f) (.half b) := by
  have pr := h.P.mul h.R
  have rr := h.R.mul h.R
  have a := rr.scale 36
  exact ⟨a, pr.scale 12, ((h.P.mul h.P).scale 4).add (pr.scale 8),
    (pr.scale 24).sub rr, (a.mul pr).scale 8⟩

theorem EllipseHolds.check {q : EllipsePoly} {w : Ellipse} (h : EllipseHolds C q w)
    {G H t : Poly4} {x y z : Value} (hg : Holds C s d G x) (hh : Holds C s d H y)
    (ht : Holds C s d t z) {tangent : Bool} (hok : w.test C tangent d x y z = true) :
    q.check tangent G H t = true := by
  have line := (h.E.left hg).sub (h.M.left hh)
  cases tangent with
  | true => exact line.neg.nonneg hok
  | false =>
    have md := ((h.E.mul (h.B.sub h.M)).left hg).sub
      (((h.A.mul h.E).sub (h.B.mul h.M)).left hh)
    have prod := h.K.left ht
    have sq := line.product line
    rw [show d + 2 + (d + 2) = d + 4 + d by omega] at sq
    have h1 := (prod.scale 2).sub md
    have h2 := (((prod.sub md).product ht).scale 4).sub sq
    simp only [Ellipse.test, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    exact Bool.and_eq_true_iff.mpr ⟨h1.nonneg hok.1, h2.nonneg hok.2⟩

def VRow.corner (v : VRow) : Value := -v.L - v.H

def support (C : Ctx) (f : VForms) (method : Method) (v : VRow) : Bool :=
  let t := v.corner
  v.G.nonneg C v.deg && v.H.nonneg C v.deg && t.nonneg C v.deg &&
    match method with
    | .box => (4 •ᵥ t - v.G).nonneg C v.deg
    | .tangentOne => (Ellipse.one f).test C true v.deg v.G v.H t
    | .ellipseOne => (Ellipse.one f).test C false v.deg v.G v.H t
    | .tangentHalf => (Ellipse.half f).test C true v.deg v.G v.H t
    | .ellipseHalf => (Ellipse.half f).test C false v.deg v.G v.H t

theorem RowHolds.support_ok (hu : RowHolds C s u v) (hf : FormsHolds C f b)
    {method : Method} (h : support C b method v = true) : supportPoly f method u = true := by
  have ht : Holds C s u.deg u.corner v.corner := hu.L.neg.sub hu.H
  simp only [support, ← hu.deg, Bool.and_eq_true] at h
  simp only [supportPoly, Bool.and_eq_true]
  refine ⟨⟨⟨hu.G.nonneg h.1.1.1, hu.H.nonneg h.1.1.2⟩, ht.nonneg h.1.2⟩, ?_⟩
  cases method with
  | box => exact ((ht.scale 4).sub hu.G).nonneg h.2
  | tangentOne => exact hf.one.check hu.G hu.H ht (tangent := true) h.2
  | ellipseOne => exact hf.one.check hu.G hu.H ht (tangent := false) h.2
  | tangentHalf => exact hf.halfEllipse.check hu.G hu.H ht (tangent := true) h.2
  | ellipseHalf => exact hf.halfEllipse.check hu.G hu.H ht (tangent := false) h.2

def endpoints (C : Ctx) (f : VForms) (method : Method) (raw : Bool) (v : VRow) : Bool :=
  (v.L.z != 0 || v.G.z != 0 || v.H.z != 0 || v.Z.z != 0) &&
    support C f method v && (v.Z.zero C v.deg || (raw && support C f method v.thirdEnd))

theorem RowHolds.endpoints_ok (hu : RowHolds C 1 u v) (hf : FormsHolds C f b)
    {method : Method} {raw : Bool} (h : endpoints C b method raw v = true) :
    checkEndpoints f method raw u = true := by
  simp only [endpoints, Bool.and_eq_true, Bool.or_eq_true] at h
  simp only [checkEndpoints, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨hu.gcd_pos (by simpa only [Bool.or_eq_true] using h.1.1),
    hu.primitive.support_ok hf h.1.2⟩, ?_⟩
  rcases h.2 with hz | ⟨hr, ht⟩
  · exact .inl (hu.primitive.Z.zero (by rw [hu.primitive.deg]; exact hz))
  · exact .inr ⟨hr, hu.primitive.thirdEnd.support_ok hf ht⟩

structure VCheckedRow where
  ok : Bool
  row : VRow

def pair (C : Ctx) (indep large : Bool) (c : Cell) (p : Pair) : VCheckedRow :=
  let f := c.forms indep large
  let get := fun r : Row => (forms C c indep large).row indep r.index
  let valid := rowOK large f
  match p with
  | .raw j => ⟨valid j, (get j).scale (3 * D_ext)⟩
  | .atZero j =>
    let v := get j
    ⟨valid j && (-v.Z).nonneg C v.deg, v.zeroEnd.scale (3 * D_ext)⟩
  | .atThird i =>
    let u := get i
    ⟨valid i && u.Z.nonneg C u.deg, u.thirdEnd.scale D_ext⟩
  | .eliminate i j =>
    let u := get i
    let v := get j
    let lo := u.Z
    let hi := -v.Z
    let result := (u.times hi v.deg).plus (v.times lo u.deg)
    let strict := strictPair f i j (f.row indep i.index) (f.row indep j.index)
    ⟨valid i && valid j && lo.nonneg C u.deg && hi.nonneg C v.deg &&
      strict && result.Z.zero C result.deg, result.scale 3⟩

theorem pair_ok {i l : Bool} {c : Cell} {p : Pair} (h : (pair C i l c p).ok = true) :
    (pairPoly i l c p).ok = true ∧ RowHolds C 1 (pairPoly i l c p).row (pair C i l c p).row := by
  have get := (FormsHolds.cell C c i l).row i
  cases p with
  | raw j => exact ⟨h, (get j.index).scale _⟩
  | atZero j =>
    have hv := get j.index
    simp only [pair, pairPoly, Bool.and_eq_true, ← hv.deg] at h ⊢
    exact ⟨⟨h.1, hv.Z.neg.nonneg h.2⟩, hv.zeroEnd.scale _⟩
  | atThird j =>
    have hu := get j.index
    simp only [pair, pairPoly, Bool.and_eq_true, ← hu.deg] at h ⊢
    exact ⟨⟨h.1, hu.Z.nonneg h.2⟩, hu.thirdEnd.scale _⟩
  | eliminate a b =>
    have hu := get a.index
    have hv := get b.index
    have hr := (hu.times hv.Z.neg).plus (hv.times hu.Z) (Nat.add_comm _ _)
    simp only [pair, pairPoly, Bool.and_eq_true, ← hu.deg, ← hv.deg] at h ⊢
    obtain ⟨⟨⟨⟨hab, hlo⟩, hhi⟩, hstrict⟩, hz⟩ := h
    exact ⟨⟨⟨⟨⟨hab, hu.Z.nonneg hlo⟩, hv.Z.neg.nonneg hhi⟩, hstrict⟩,
      hr.Z.zero (by rw [hr.deg]; exact hz)⟩, hr.scale 3⟩

def ordinary (C : Ctx) (i l : Bool) (c : Cell) (r : Rule) : Bool :=
  let f := forms C c i l
  match r with
  | .single method p =>
    let a := pair C i l c p
    a.ok && endpoints C f method p.isRaw a.row
  | .mix method p q code =>
    let a := pair C i l c p
    let b := pair C i l c q
    a.ok && b.ok && endpoints C f method (p.isRaw || q.isRaw) (mix f.N a.row b.row code)

/-- Transfer each successful packed leaf to the exact sparse Boolean
consumed by `checkTree`. No information about the particular forest is used. -/
theorem ordinary_ok {i l : Bool} {c : Cell} {r : Rule} (h : ordinary C i l c r = true) :
    checkOrdinary i l c r = true := by
  have hf := FormsHolds.cell C c i l
  cases r with
  | single method p =>
    simp only [ordinary, checkOrdinary, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hu⟩ := pair_ok h.1
    exact ⟨ha, hu.endpoints_ok hf h.2⟩
  | mix method p q code =>
    simp only [ordinary, checkOrdinary, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hu⟩ := pair_ok h.1.1
    obtain ⟨hb, hv⟩ := pair_ok h.1.2
    exact ⟨⟨ha, hb⟩, (hu.mixed hv hf.N code).endpoints_ok hf h.2⟩

/-- Choose the digit layout per terminal. The tests themselves verify both
degree and magnitude bounds. An undersized layout cannot certify a sign. -/
def layout (i l : Bool) (c : Cell) (r : Rule) : Ctx :=
  let d := fun p => (pairPoly i l c p).row.deg
  let degree := fun (method : Method) (m : Nat) =>
    match method with
    | .box => m
    | .tangentOne | .tangentHalf => m + 2
    | .ellipseOne | .ellipseHalf => 2 * m + 4
  let top := match r with
    | .single method p => degree method (d p)
    | .mix method p q _ => degree method (max (d p) (d q))
  -- Reserve space for the exterior-cost factors, then allow growth per
  -- degree from the cell scale and the sums of the linear forms.
  ⟨top + 1, 256 + (c.scale.log2 + 11) * top⟩

/-- Keep the tree visible during proof search. Each terminal is a separate
kernel reduction, so its temporary arithmetic can be released immediately. -/
structure Verified (i l : Bool) (c : Cell) {n : Nat} (t : Tree true n) : Prop where
  ok : checkTree i l c t = true

namespace Verified
variable {i l : Bool} {c : Cell}

theorem terminal {r : Rule} (h : ordinary (layout i l c r) i l c r = true) :
    Verified i l c (.terminal r) := ⟨ordinary_ok (C := layout i l c r) h⟩

theorem contact {a : true = true} (h : checkContact c l = true) :
    Verified i l c (.contact a) := ⟨h⟩

theorem split {n m : Nat} {e : Edge} {left : Tree true n} {right : Tree true m}
    (hl : Verified i l (c.divide e).1 left)
    (hr : Verified i l (c.divide e).2 right) :
    Verified i l c (.split e left right) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨hl.ok, hr.ok⟩⟩

end Verified
end Game7.Round5.Packed

/-!
## The four roots

The low bit is `indep` and the high bit is `large`. Each split passes the
actual two children of `Cell.divide` to its subproofs. The terminal tactic
runs separately for each of the 467 ordinary and four contact occurrences.
-/

namespace Game7.FinalClosure
open Game7.Round5 Game7.Round5.Packed

section

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- Small regime, second side independent, 120 leaves. -/
theorem root0_ok : checkTree false false rootCell reduced.root0 = true := by
  apply Verified.ok
  repeat' first
    | apply Verified.split
    | apply Verified.terminal; decide +kernel

/-- Small regime, first side independent, 136 leaves. -/
theorem root1_ok : checkTree true false rootCell reduced.root1 = true := by
  apply Verified.ok
  repeat' first
    | apply Verified.split
    | apply Verified.terminal; decide +kernel

/-- Large regime, second side independent, 114 leaves. -/
theorem root2_ok : checkTree false true rootCell reduced.root2 = true := by
  apply Verified.ok
  repeat' first
    | apply Verified.split
    | apply Verified.terminal; decide +kernel
    | apply Verified.contact; decide +kernel

/-- Large regime, first side independent, 101 leaves. -/
theorem root3_ok : checkTree true true rootCell reduced.root3 = true := by
  apply Verified.ok
  repeat' first
    | apply Verified.split
    | apply Verified.terminal; decide +kernel
    | apply Verified.contact; decide +kernel

end

/-- The split on the two Boolean fields visits the roots in order 0, 2, 1, 3. -/
theorem scalar_state_impossible (s : Game7.FinalClosure.ScalarState) : False := by
  cases hi : s.indep <;> cases hl : s.large
  · exact forest_sound reduced.root0 root0_ok s hi hl
  · exact forest_sound reduced.root2 root2_ok s hi hl
  · exact forest_sound reduced.root1 root1_ok s hi hl
  · exact forest_sound reduced.root3 root3_ok s hi hl

end Game7.FinalClosure

-- ==================== DenseHalfK4Free_Below0671.lean ====================

/-!
# Unconditional Balanced Bipartition of `K₄`-Free Graphs Below `0.0671`

Composes:
1. `Game7.FinalClosure.graph_to_scalar_state` (Links 2 & 3: graph split, both ellipses,
   triangle-counting deficit bound, valid ordering, interior cut, and 18 strict rows)
2. `Game7.FinalClosure.scalar_state_impossible` (Link 1: pure-kernel 471-leaf forest
   verification + `r5_contact.lean` contact-box exclusion)
3. `Game7.Round4.k4_free_asymptotic_iff_weighted` (exact blow-up equivalence & rounding)

Proves unconditionally that every large `K₄`-free graph on `n` vertices admits a
balanced bipartition with at most `(C_cert + ε) n²` edges inside each part, where
`C_cert < 671 / 10000`.
-/

namespace Game7.FinalClosure

open Arxiv.«2611.07082» Game7.Round3 Game7.Round4

private lemma edgeSum_smul {k : ℕ} (H : SimpleGraph (Fin k)) (r : ℝ) (x : Fin k → ℝ) :
    edgeSum H (fun i => r * x i) = r ^ 2 * edgeSum H x := by
  unfold edgeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [Sym2.map_mk, Sym2.mul_mk]
    ring

private lemma edgeSum_zero {k : ℕ} (H : SimpleGraph (Fin k)) :
    edgeSum H (fun _ => (0 : ℝ)) = 0 := by
  unfold edgeSum
  refine Finset.sum_eq_zero fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ i j => simp

/-- Exact weighted fractional bisection at `C_cert` for every finite `K₄`-free graph
and every nonnegative vertex weighting. -/
theorem weighted_fractional_bisection_below_0671
    (k : ℕ) (H : SimpleGraph (Fin k)) (hH : H.CliqueFree 4)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ x : Fin k → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧
      2 * (∑ i, x i) = (∑ i, w i) ∧
      edgeSum H x ≤ C_cert * (∑ i, w i) ^ 2 ∧
      edgeSum H (fun i => w i - x i) ≤ C_cert * (∑ i, w i) ^ 2 := by
  let W := ∑ i, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · have hwi : ∀ i, w i = 0 := by
      intro i
      have hle : w i ≤ W := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      linarith [hw i, hW0]
    refine ⟨fun _ => 0, fun i => ⟨le_rfl, (hwi i).symm.le⟩, ?_, ?_, ?_⟩
    · simp [hwi]
    · rw [edgeSum_zero]; exact mul_nonneg (by linarith [C_cert_lower]) (sq_nonneg _)
    · have : (fun i => w i - (0 : ℝ)) = fun _ => 0 := by funext i; simp [hwi i]
      rw [this, edgeSum_zero]; exact mul_nonneg (by linarith [C_cert_lower]) (sq_nonneg _)
  · let w' : Fin k → ℝ := fun i => W⁻¹ * w i
    have hw' : ∀ i, 0 ≤ w' i := fun i => mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw i)
    have hsum' : ∑ i, w' i = 1 := by
      change ∑ i, W⁻¹ * w i = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hW_pos.ne'
    have hgood : ∃ x' : Fin k → ℝ, (∀ i, 0 ≤ x' i ∧ x' i ≤ w' i) ∧
        2 * (∑ i, x' i) = 1 ∧
        edgeSum H x' ≤ C_cert ∧
        edgeSum H (fun i => w' i - x' i) ≤ C_cert := by
      by_contra hnone
      have hfail : ∀ x' : Fin k → ℝ, (∀ i, 0 ≤ x' i ∧ x' i ≤ w' i) →
          2 * (∑ i, x' i) = 1 →
          max (edgeSum H x') (edgeSum H (fun i => w' i - x' i)) > C_cert := by
        intro x' hx' hxs
        by_contra hle
        push Not at hle
        exact hnone ⟨x', hx', hxs, (le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
      obtain ⟨s⟩ := graph_to_scalar_state H hH w' hw' hsum' hfail
      exact scalar_state_impossible s
    obtain ⟨x', hx', hxs, ha', hb'⟩ := hgood
    let x : Fin k → ℝ := fun i => W * x' i
    have hW_ne : W ≠ 0 := hW_pos.ne'
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro i
      constructor
      · exact mul_nonneg hW_pos.le (hx' i).1
      · calc W * x' i ≤ W * w' i := mul_le_mul_of_nonneg_left (hx' i).2 hW_pos.le
          _ = w i := by dsimp [w']; rw [← mul_assoc, mul_inv_cancel₀ hW_ne, one_mul]
    · change 2 * (∑ i, W * x' i) = W
      rw [← Finset.mul_sum]
      calc 2 * (W * ∑ i, x' i) = W * (2 * ∑ i, x' i) := by ring
        _ = W * 1 := by rw [hxs]
        _ = W := mul_one W
    · change edgeSum H (fun i => W * x' i) ≤ C_cert * W ^ 2
      rw [edgeSum_smul]
      linarith [mul_le_mul_of_nonneg_left ha' (sq_nonneg W)]
    · have hsub : (fun i => w i - x i) = fun i => W * (w' i - x' i) := by
        funext i
        dsimp [x, w']
        field_simp [hW_ne]
      change edgeSum H (fun i => w i - x i) ≤ C_cert * W ^ 2
      rw [hsub, edgeSum_smul]
      linarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg W)]

end Game7.FinalClosure

namespace Arxiv.«2611.07082»

/-- Strict certificate bound below the `0.0671` threshold of Theorem 1.8. -/
theorem C_cert_lt_0671 : (Game7.FinalClosure.C_cert : ℝ) < 671 / 10000 :=
  Game7.FinalClosure.C_cert_lt_0671

/-- Unconditional asymptotic balanced bipartition of `K₄`-free graphs with both
parts having at most `(C_cert + ε) n²` internal edges, where `C_cert < 0.0671`. -/
theorem k4_free_balanced_bipartition_below_0671 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (Game7.FinalClosure.C_cert + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (Game7.FinalClosure.C_cert + ε) * n ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨x, hx, hs, ha, hc⟩ :=
    Game7.FinalClosure.weighted_fractional_bisection_below_0671 n G hG
      (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs ha hc
  obtain ⟨A, hb, hA, hB⟩ := Game7.Round4.fractional_bisection_round n G x hx hs
  have ht : (1 : ℝ) < n * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hk : (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show (n - 1) / 2 ≤ n by omega)
  have he : Game7.FinalClosure.C_cert * n ^ 2 + (((n - 1) / 2 : ℕ) : ℝ) ≤
      (Game7.FinalClosure.C_cert + ε) * n ^ 2 := by
    linarith only [hk, mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n)]
  exact ⟨A, hb, hA.trans ((add_le_add_left ha _).trans he), hB.trans ((add_le_add_left hc _).trans he)⟩

/-- Direct unconditional corollary at the explicit rational threshold `671 / 10000`. -/
theorem k4_free_balanced_bipartition_0671 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (671 / 10000 : ℝ) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (671 / 10000 : ℝ) * n ^ 2 := by
  have hgap : (0 : ℝ) < 671 / 10000 - Game7.FinalClosure.C_cert :=
    sub_pos.mpr C_cert_lt_0671
  obtain ⟨N, hN⟩ := k4_free_balanced_bipartition_below_0671
    (671 / 10000 - Game7.FinalClosure.C_cert) hgap
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨A, hbal, hA, hB⟩ := hN n hn G hG
  have hsum : Game7.FinalClosure.C_cert + (671 / 10000 - Game7.FinalClosure.C_cert) =
      (671 / 10000 : ℝ) := by ring
  rw [hsum] at hA hB
  exact ⟨A, hbal, hA, hB⟩

end Arxiv.«2611.07082»
