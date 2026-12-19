import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence

/-!
# A 26-vertex counterexample to Written on the Wall II, Conjecture 58

Use a four-cycle on 0,1,2,3 and a clique on the remaining vertices.
Join the clique vertex 4 to the ends of the edge 0–1. For every order N ≥ 26
the average neighborhood independence is (N+5)/N, a six-vertex induced
subgraph is bipartite, and every induced forest has at most five vertices.
-/

namespace WrittenOnTheWallII.GraphConjecture58

open SimpleGraph Finset

private def witness (N : ℕ) : SimpleGraph (Fin N) where
  Adj x y := x.val ≠ y.val ∧
    ((x.val < 4 ∧ y.val < 4 ∧ x.val % 2 ≠ y.val % 2) ∨
      (4 ≤ x.val ∧ 4 ≤ y.val) ∨
      (x.val = 4 ∧ y.val ≤ 1) ∨ (y.val = 4 ∧ x.val ≤ 1))
  symm := ⟨by intros; omega⟩
  loopless := ⟨by intros; omega⟩

private instance (N : ℕ) : DecidableRel (witness N).Adj := by
  intro x y
  unfold witness
  dsimp only
  infer_instance

variable {N : ℕ}

private lemma connected (hN : 7 ≤ N) : (witness N).Connected := by
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  let d : Fin N := ⟨4, by omega⟩
  have ha : (witness N).Adj a d := by simp [witness, a, d]
  have hb : (witness N).Adj b d := by simp [witness, b, d]
  have reach (v : Fin N) : (witness N).Reachable v d := by
    by_cases hv : v = d
    · exact hv ▸ Reachable.rfl
    have : (witness N).Adj v d ∨ (witness N).Adj v a ∨ (witness N).Adj v b := by
      simp only [witness, a, b, d] at hv ⊢
      omega
    rcases this with h | h | h
    · exact h.reachable
    · exact h.reachable.trans ha.reachable
    · exact h.reachable.trans hb.reachable
  exact ((witness N).connected_iff).mpr ⟨fun u v ↦ (reach u).trans (reach v).symm, ⟨d⟩⟩

/-- Two cliques cover the neighborhood of each of the first five vertices.
Every remaining vertex has a clique neighborhood. -/
private def slot (v w : Fin N) : ℕ :=
  if v.val ≤ 4 ∧ 2 ≤ w.val ∧ w.val ≠ 4 then 1 else 0

private lemma slot_adj {v x y : Fin N} (hx : (witness N).Adj v x)
    (hy : (witness N).Adj v y) (hne : x ≠ y) (hs : slot v x = slot v y) :
    (witness N).Adj x y := by
  simp only [witness, slot] at hx hy hs ⊢
  split_ifs at hs <;> omega

private lemma local_upper (v : Fin N) :
    (witness N).indepNeighborsCard v ≤ if v.val ≤ 4 then 2 else 1 := by
  let H := (witness N).induce ((witness N).neighborSet v)
  obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := H)
  change H.indepNum ≤ _
  rw [← hs.card_eq]
  let t := range (if v.val ≤ 4 then 2 else 1)
  have hc : s.card ≤ t.card := by
    refine card_le_card_of_injOn (fun x ↦ slot v x.val) ?_ ?_
    · intro x _
      rw [mem_coe, mem_range]
      simp only [slot]
      split_ifs <;> omega
    · intro x hx y hy he
      by_contra hne
      exact hs.isIndepSet hx hy hne
        (induce_adj.mpr (slot_adj x.property y.property (fun h ↦ hne (Subtype.ext h)) he))
  exact hc.trans_eq (card_range _)

/-- Each of the five exceptional neighborhoods contains a nonadjacent pair. -/
private lemma two_neighbors (hN : 7 ≤ N) (v : Fin N) (hv : v.val ≤ 4) :
    ∃ x y : Fin N, (witness N).Adj v x ∧ (witness N).Adj v y ∧ x ≠ y ∧
      ¬ (witness N).Adj x y := by
  by_cases h : v.val = 4
  · refine ⟨⟨0, by omega⟩, ⟨5, by omega⟩, ?_⟩
    norm_num [witness, Fin.ext_iff]
    omega
  by_cases h' : v.val % 2 = 0
  · refine ⟨⟨1, by omega⟩, ⟨3, by omega⟩, ?_⟩
    norm_num [witness, Fin.ext_iff]
    omega
  · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_⟩
    norm_num [witness, Fin.ext_iff]
    omega

private lemma local_eq (hN : 7 ≤ N) (v : Fin N) :
    (witness N).indepNeighborsCard v = if v.val ≤ 4 then 2 else 1 := by
  refine le_antisymm (local_upper v) ?_
  let H := (witness N).induce ((witness N).neighborSet v)
  change _ ≤ H.indepNum
  split
  next hv =>
    obtain ⟨x, y, hx, hy, hne, hxy⟩ := two_neighbors hN v hv
    let a : (witness N).neighborSet v := ⟨x, hx⟩
    let b : (witness N).neighborSet v := ⟨y, hy⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
    have hs : H.IsIndepSet (↑({a, b} : Finset _) : Set _) := by
      rw [IsIndepSet, coe_pair, Set.pairwise_pair]
      exact fun _ ↦ ⟨hxy, fun h ↦ hxy h.symm⟩
    exact (card_pair hab).symm.trans_le hs.card_le_indepNum
  next hv =>
    have h : (witness N).Adj v ⟨4, by omega⟩ := by simp only [witness]; omega
    let a : (witness N).neighborSet v := ⟨_, h⟩
    have hs : H.IsIndepSet (↑({a} : Finset _) : Set _) := by
      rw [IsIndepSet, coe_singleton]
      exact Set.pairwise_singleton _ _
    exact (card_singleton a).symm.trans_le hs.card_le_indepNum

private lemma average_eq (hN : 7 ≤ N) : (witness N).l_avg = (N + 5 : ℝ) / N := by
  have hf : (univ.filter (fun v : Fin N ↦ v.val ≤ 4)).card = 5 := by
    let s : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      ⟨3, by omega⟩, ⟨4, by omega⟩}
    have he : univ.filter (fun v : Fin N ↦ v.val ≤ 4) = s := by
      ext v
      simp only [s, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    rw [he]
    simp [s, Fin.ext_iff]
  have hsum : (∑ v : Fin N, (witness N).indepNeighborsCard v) = N + 5 := by
    have hi (v : Fin N) : (witness N).indepNeighborsCard v =
        1 + if v.val ≤ 4 then 1 else 0 := by
      rw [local_eq hN]
      split <;> rfl
    simp_rw [hi]
    rw [sum_add_distrib, sum_boole, hf]
    simp
  unfold l_avg averageIndepNeighbors indepNeighbors
  rw [← Nat.cast_sum, hsum, Fintype.card_fin]
  push_cast
  rfl

/-- The cycle and one edge of the clique away from the joining vertex
form the disjoint union of a four-cycle and an edge. -/
private lemma bip_lower (hN : 7 ≤ N) : 6 ≤ (witness N).b := by
  let s : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
    ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}
  have hb : ((witness N).induce s).IsBipartite := by
    rw [induce_isBipartite_iff_exists_coloring]
    refine ⟨fun v ↦ ⟨v.val % 2, by omega⟩, ?_⟩
    intro x hx y hy hxy
    simp only [s, mem_insert, mem_singleton, witness, ne_eq, Fin.ext_iff] at hx hy hxy ⊢
    omega
  have hs : s.card = 6 := by simp [s, Fin.ext_iff]
  have hl : 6 ≤ (witness N).largestInducedBipartiteSubgraphSize := by
    apply le_csSup
    · exact ⟨Fintype.card (Fin N), fun _ ⟨t, _, h⟩ ↦ h ▸ t.card_le_univ⟩
    · exact ⟨s, hb, hs⟩
  unfold b
  exact_mod_cast hl

/-! ## Forests omit a cycle vertex and use at most two clique vertices -/

private lemma clique_part_le {s : Finset (Fin N)}
    (h : ((witness N).induce s).IsAcyclic) :
    (s.filter fun v ↦ 4 ≤ v.val).card ≤ 2 := by
  apply le_of_not_gt
  intro hcard
  let t := s.filter fun v ↦ 4 ≤ v.val
  have ht : (witness N).IsClique (↑t : Set (Fin N)) := by
    intro x hx y hy hne
    exact ⟨fun he ↦ hne (Fin.ext he), Or.inr (Or.inl
      ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2⟩)⟩
  have hfree := h.cliqueFree (n := t.card) hcard
  exact (cliqueFree_induce_iff _ _ _).mp hfree
    (coe_subset.mpr (filter_subset _ _)) ⟨ht, rfl⟩

private lemma cycle_part_le (hN : 7 ≤ N) {s : Finset (Fin N)}
    (h : ((witness N).induce s).IsAcyclic) :
    (s.filter fun v ↦ ¬4 ≤ v.val).card ≤ 3 := by
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  let c : Fin N := ⟨2, by omega⟩
  let d : Fin N := ⟨3, by omega⟩
  let t : Finset (Fin N) := {a, b, c, d}
  have hs : (s.filter fun v ↦ ¬4 ≤ v.val) ⊆ t := by
    intro x hx
    have hlt := (mem_filter.mp hx).2
    simp only [t, a, b, c, d, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  have ht : t.card = 4 := by simp [t, a, b, c, d, Fin.ext_iff]
  apply le_of_not_gt
  intro hcard
  have he := eq_of_subset_of_card_le hs (ht.trans_le hcard)
  have hts : t ⊆ s := he ▸ filter_subset _ _
  simp only [t, insert_subset_iff, singleton_subset_iff] at hts
  let A : (↑s : Set (Fin N)) := ⟨a, hts.1⟩
  let B : (↑s : Set (Fin N)) := ⟨b, hts.2.1⟩
  let C : (↑s : Set (Fin N)) := ⟨c, hts.2.2.1⟩
  let D : (↑s : Set (Fin N)) := ⟨d, hts.2.2.2⟩
  let H := (witness N).induce (↑s : Set (Fin N))
  have hab : H.Adj A B := by simp [H, A, B, a, b, witness]
  have hbc : H.Adj B C := by simp [H, B, C, b, c, witness]
  have hcd : H.Adj C D := by simp [H, C, D, c, d, witness]
  have hda : H.Adj D A := by simp [H, D, A, d, a, witness]
  let p : H.Walk A A := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  apply h p
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp [p, Walk.cons_isPath_iff, A, B, C, D, a, b, c, d, Fin.ext_iff]

private lemma forest_upper (hN : 7 ≤ N) : (witness N).largestInducedForestSize ≤ 5 := by
  refine csSup_le' ?_
  rintro _ ⟨s, h, rfl⟩
  rw [← card_filter_add_card_filter_not (s := s) (fun v ↦ 4 ≤ v.val)]
  exact Nat.add_le_add (clique_part_le h) (cycle_part_le hN h)

/-- The same construction works at every order at least 26. -/
theorem exists_counterexample_order_N (N : ℕ) (hN : 26 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      G.Connected ∧ ¬ (Nat.ceil (G.b / G.l_avg) ≤ G.largestInducedForestSize) := by
  have h7 : 7 ≤ N := by omega
  refine ⟨witness N, inferInstance, connected h7, ?_⟩
  have hn : (26 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have hratio : (5 : ℝ) < (witness N).b / (witness N).l_avg := by
    rw [average_eq h7, lt_div_iff₀ (by positivity)]
    refine lt_of_lt_of_le ?_ (bip_lower h7)
    rw [← mul_div_assoc, div_lt_iff₀ hn0]
    linarith
  have hceil : 5 < Nat.ceil ((witness N).b / (witness N).l_avg) :=
    Nat.lt_ceil.mpr (by exact_mod_cast hratio)
  exact not_le_of_gt (lt_of_le_of_lt (forest_upper h7) hceil)

/-- A counterexample on exactly 26 vertices. -/
theorem exists_counterexample_order_26 :
    ∃ (G : SimpleGraph (Fin 26)) (_ : DecidableRel G.Adj),
      G.Connected ∧ ¬ (Nat.ceil (G.b / G.l_avg) ≤ G.largestInducedForestSize) :=
  exists_counterexample_order_N 26 le_rfl

/-- The 26-vertex example disproves Written on the Wall II, Conjecture 58. -/
theorem conjecture58 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_hG : G.Connected),
      Nat.ceil (G.b / G.l_avg) ≤ G.largestInducedForestSize := by
  intro h
  obtain ⟨G, dG, hG, hfail⟩ := exists_counterexample_order_26
  exact hfail (h (Fin 26) G hG)

end WrittenOnTheWallII.GraphConjecture58

#print axioms WrittenOnTheWallII.GraphConjecture58.exists_counterexample_order_N
#print axioms WrittenOnTheWallII.GraphConjecture58.exists_counterexample_order_26
#print axioms WrittenOnTheWallII.GraphConjecture58.conjecture58
