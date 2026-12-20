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
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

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
