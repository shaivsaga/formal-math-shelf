/-
Copyright 2025 The Formal Conjectures Authors.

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
module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Preorder.Finite

/-!
# The least counterexample order for Written on the Wall II, Conjecture 327

This adaptation of the upstream statement adds a proof of the lower bound,
a verification of the known graph, and a proof of minimality.

The lower bound only uses nonemptiness and the equality between the two domination
numbers. The matching example is the graph of Moritz Firsching and Goran Žužić
described in Formal Conjectures, WrittenOnTheWallII/GraphConjecture327.lean.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture327

open SimpleGraph

section LowerBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A maximal independent set through `v` dominates and misses every neighbor of `v`. -/
theorem indepDominationNumber_add_degree_le (v : V) :
    G.indepDominationNumber + G.degree v ≤ Fintype.card V := by
  let S : Set (Finset V) := {D | G.IsIndepSet D}
  have hv : ({v} : Finset V) ∈ S := by simp [S, IsIndepSet]
  obtain ⟨D, hvD, hI, hmax⟩ := (Set.toFinite S).exists_le_maximal hv
  change G.IsIndepSet (D : Set V) at hI
  have hdom : G.IsDominating D := by
    intro x
    by_cases h : ∃ y ∈ (D : Set V), G.Adj x y
    · exact Or.inr h
    have hi : insert x D ∈ S := by
      change G.IsIndepSet (↑(insert x D) : Set V)
      rw [Finset.coe_insert]
      exact hI.insert fun y hy _ =>
        ⟨fun e => h ⟨y, hy, e⟩, fun e => h ⟨y, hy, e.symm⟩⟩
    exact Or.inl (hmax hi (Finset.subset_insert x D) (Finset.mem_insert_self x D))
  have hdis : Disjoint D (G.neighborFinset v) := by
    refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    have e := (G.mem_neighborFinset v w).mp hw'
    exact hI (hvD (Finset.mem_singleton_self v)) hw e.ne e
  have hle : G.indepDominationNumber ≤ D.card := Nat.sInf_le ⟨D, hI, hdom, rfl⟩
  calc
    G.indepDominationNumber + G.degree v ≤ D.card + G.degree v :=
      Nat.add_le_add_right hle _
    _ = (D ∪ G.neighborFinset v).card := (Finset.card_union_of_disjoint hdis).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Count a cover of the graph by the closed neighborhoods of a dominating set. -/
private theorem cover_bound (D : Finset V) (hD : G.IsDominating D)
    (k : ℕ) (hdeg : ∀ x, G.degree x ≤ k) :
    Fintype.card V ≤ D.card * (k + 1) := by
  let N (x : V) := insert x (G.neighborFinset x)
  have hcover : Finset.univ ⊆ D.biUnion N := by
    intro x _
    apply Finset.mem_biUnion.mpr
    rcases hD x with hx | ⟨y, hy, e⟩
    · exact ⟨x, hx, Finset.mem_insert_self ..⟩
    · exact ⟨y, hy, Finset.mem_insert_of_mem ((G.mem_neighborFinset y x).mpr e.symm)⟩
  rw [← Finset.card_univ]
  exact (Finset.card_le_card hcover).trans <|
    Finset.card_biUnion_le_card_mul D N _ fun x _ =>
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hdeg x))

/-- An adjacent dominating pair covers every vertex by its two *open* neighborhoods. -/
private theorem pair_bound {x y : V} (e : G.Adj x y)
    (hD : G.IsDominating (↑({x, y} : Finset V) : Set V)) :
    Fintype.card V ≤ G.degree x + G.degree y := by
  have hcover : Finset.univ ⊆ G.neighborFinset x ∪ G.neighborFinset y := by
    intro z _
    simp only [Finset.mem_union, mem_neighborFinset]
    have hz := hD z
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | ⟨w, rfl | rfl, hw⟩
    · exact Or.inr e.symm
    · exact Or.inl e
    · exact Or.inl hw.symm
    · exact Or.inr hw.symm
  rw [← Finset.card_univ]
  exact (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)

/-- Every nonempty finite graph with `3γ = i` has at least twelve vertices. -/
theorem order_ge_twelve [Nonempty V]
    (h : 3 * G.dominationNumber = G.indepDominationNumber) : 12 ≤ Fintype.card V := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isNDominatingSet_dominationNumber
  have hdeg (x : V) : 3 * D.card + G.degree x ≤ Fintype.card V := by
    rw [hcard, h]
    exact indepDominationNumber_add_degree_le G x
  -- If D were independent, i ≤ γ. Equality would force D to be empty.
  have hedge : ∃ x ∈ D, ∃ y ∈ D, G.Adj x y := by
    by_contra hn
    have hi : G.IsIndepSet (D : Set V) := fun x hx y hy _ e => hn ⟨x, hx, y, hy, e⟩
    have hle : G.indepDominationNumber ≤ D.card := Nat.sInf_le ⟨D, hi, hD, rfl⟩
    have hempty : D = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨x⟩ := ‹Nonempty V›
    simpa [hempty] using hD x
  obtain ⟨x, hx, y, hy, e⟩ := hedge
  -- The edge rules out sizes zero and one. At size two both endpoints are covered
  -- by the open neighborhoods, so there is no need to count either endpoint twice.
  by_cases hsmall : D.card ≤ 2
  · have heq : ({x, y} : Finset V) = D := by
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff, hx, hy]
      · rwa [Finset.card_pair e.ne]
    rw [← heq] at hD hdeg
    have hbound := pair_bound G e hD
    have hx' := hdeg x
    have hy' := hdeg y
    rw [Finset.card_pair e.ne] at hx' hy'
    omega
  · -- At order at most eleven, three or more dominators force every degree to be
    -- at most two. The resulting cover bound forces every degree to be zero.
    by_contra! hn
    have hlow (z : V) : G.degree z ≤ 2 := by
      have := hdeg z
      omega
    have hbound := cover_bound G D hD 2 hlow
    have hpos : 0 < G.degree x :=
      Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr e⟩
    have := hdeg x
    omega

end LowerBound

/-! ## The example of Firsching and Žužić -/

namespace Witness

/-- Each edge is listed just once. Number the vertices as
`u = 0`, `v = 1`, `aⱼ = j + 2`, `bⱼ = j + 7` for `0 ≤ j < 5`. -/
def edgesFrom : Fin 12 → Finset (Fin 12)
  | 0 => {1, 2, 3, 4, 5, 6}
  | 1 => {7, 8, 9, 10, 11}
  | 2 | 3 => {10}
  | 4 | 5 => {7}
  | 6 => {10, 11}
  | _ => ∅

/-- The 12-vertex counterexample described in the upstream problem. -/
def G : SimpleGraph (Fin 12) := fromRel fun x y => y ∈ edgesFrom x

instance : DecidableRel G.Adj := by
  unfold G
  infer_instance

private theorem pair_total : G.IsTotalDominatingSet {0, 1} := by
  unfold IsTotalDominatingSet
  decide

theorem connected : G.Connected := by
  refine (G.connected_iff_exists_forall_reachable).mpr ⟨0, fun x => ?_⟩
  obtain ⟨y, hy, e⟩ := pair_total x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact e.symm.reachable
  · exact (show G.Adj 0 1 by decide).reachable.trans e.symm.reachable

theorem dominationNumber_eq : G.dominationNumber = 2 := by
  have hpair : G.IsDominating (↑({0, 1} : Finset (Fin 12)) : Set (Fin 12)) :=
    fun x => Or.inr (pair_total x)
  have hle := G.dominationNumber_le_of_isDominating {0, 1} hpair
  rw [Finset.card_pair (by decide : (0 : Fin 12) ≠ 1)] at hle
  obtain ⟨D, hD, hc⟩ := G.exists_isNDominatingSet_dominationNumber
  have hcover := cover_bound G D hD 6 (by decide)
  rw [Fintype.card_fin] at hcover
  omega

/-- A vertex belongs to an independent dominating set exactly when none of its
neighbors do. This lets us reason only about the small neighborhoods of the example. -/
private theorem indep_size (D : Finset (Fin 12)) (hi : G.IsIndepSet D)
    (hd : G.IsDominating D) : 6 ≤ D.card := by
  have rule (x : Fin 12) (N : Finset (Fin 12)) (e : G.neighborFinset x = N) :
      x ∈ D ↔ ∀ y ∈ N, y ∉ D := by
    rw [← e]
    constructor
    · intro hx y hy hyD
      have hxy := (G.mem_neighborFinset x y).mp hy
      exact hi hx hyD hxy.ne hxy
    · intro h
      rcases hd x with hx | ⟨y, hy, hxy⟩
      · exact hx
      · exact (h y ((G.mem_neighborFinset x y).mpr hxy) hy).elim
  have h0 := rule 0 {1, 2, 3, 4, 5, 6} (by decide)
  have h1 := rule 1 {0, 7, 8, 9, 10, 11} (by decide)
  have h2 := rule 2 {0, 10} (by decide)
  have h3 := rule 3 {0, 10} (by decide)
  have h4 := rule 4 {0, 7} (by decide)
  have h5 := rule 5 {0, 7} (by decide)
  have h6 := rule 6 {0, 10, 11} (by decide)
  have h7 := rule 7 {1, 4, 5} (by decide)
  have h8 := rule 8 {1} (by decide)
  have h9 := rule 9 {1} (by decide)
  have h10 := rule 10 {1, 2, 3, 6} (by decide)
  have h11 := rule 11 {1, 6} (by decide)
  simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have six (S : Finset (Fin 12)) (hc : S.card = 6) (hs : S ⊆ D) : 6 ≤ D.card :=
    hc ▸ Finset.card_le_card hs
  -- A selected center forces its entire side of the bipartition.
  by_cases hu : 0 ∈ D
  · refine six {0, 7, 8, 9, 10, 11} (by decide) ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    grind only
  by_cases hv : 1 ∈ D
  · refine six {1, 2, 3, 4, 5, 6} (by decide) ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    grind only
  -- Without either center, selecting b₃ forces a₂, a₃ and b₄.
  by_cases hb₃ : 10 ∈ D
  · refine six {4, 5, 8, 9, 10, 11} (by decide) ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    grind only
  -- Otherwise a₀, a₁, b₁ and b₂ are forced, plus one vertex from each pair.
  obtain ⟨a, ha, haD⟩ : ∃ a ∈ ({4, 7} : Finset (Fin 12)), a ∈ D := by
    simp
    grind only
  obtain ⟨b, hb, hbD⟩ : ∃ b ∈ ({6, 11} : Finset (Fin 12)), b ∈ D := by
    simp
    grind only
  have count : ∀ x ∈ ({4, 7} : Finset (Fin 12)), ∀ y ∈ ({6, 11} : Finset (Fin 12)),
      ({2, 3, 8, 9, x, y} : Finset (Fin 12)).card = 6 := by decide
  refine six {2, 3, 8, 9, a, b} (count a ha b hb) ?_
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  grind only

theorem indepDominationNumber_eq : G.indepDominationNumber = 6 := by
  have hex : ∃ D, G.IsNIndepDominatingSet 6 D := by
    refine ⟨{0, 7, 8, 9, 10, 11}, ?_, ?_, by decide⟩
    · decide
    · unfold IsDominating
      simp only [Finset.mem_coe]
      decide
  apply le_antisymm (Nat.sInf_le hex)
  refine le_csInf ⟨6, hex⟩ ?_
  rintro n ⟨D, hi, hd, rfl⟩
  exact indep_size D hi hd

theorem ratio : 3 * G.dominationNumber = G.indepDominationNumber := by
  rw [dominationNumber_eq, indepDominationNumber_eq]

/-- If each member of a total dominating set is the only neighbor in it of
some vertex, then deleting any member destroys total domination. -/
private theorem minimal (S : Finset (Fin 12)) (ht : G.IsTotalDominatingSet S)
    (hp : ∀ x ∈ S, ∃ y, ∀ z ∈ S, G.Adj y z → z = x) :
    G.IsMinimalTotalDominatingSet S := by
  refine ⟨ht, fun T hT hdom => hT.2 ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := hp x hx
  obtain ⟨z, hz, e⟩ := hdom y
  exact (hy z (hT.1 hz) e) ▸ hz

theorem not_wellTotallyDominated : ¬G.IsWellTotallyDominated := by
  have htwo := minimal {0, 1} pair_total (by decide)
  have hthree := minimal {1, 7, 10} (by
    unfold IsTotalDominatingSet
    decide) (by decide)
  intro h
  exact (by decide : ({0, 1} : Finset (Fin 12)).card ≠ ({1, 7, 10} : Finset (Fin 12)).card)
    (h _ _ htwo hthree)

end Witness

/-- The least order of a counterexample to WOWII 327 is exactly twelve. -/
theorem least_counterexample_order :
    IsLeast {n : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.Connected ∧ 3 * G.dominationNumber = G.indepDominationNumber ∧
        ¬ G.IsWellTotallyDominated} 12 := by
  constructor
  · exact ⟨Fin 12, inferInstance, inferInstance, Witness.G, inferInstance, Fintype.card_fin _,
      Witness.connected, Witness.ratio, Witness.not_wellTotallyDominated⟩
  · rintro n ⟨V, hV, heq, G, hdec, rfl, hc, h, -⟩
    have : Nonempty V := hc.nonempty
    exact order_ge_twelve G h

/-- The original negated conjecture, with the quantifiers from Formal Conjectures. -/
theorem conjecture327 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (_hG : G.Connected)
      (_h : 3 * G.dominationNumber = G.indepDominationNumber),
      IsWellTotallyDominated G := by
  intro h
  exact Witness.not_wellTotallyDominated (h (Fin 12) Witness.G Witness.connected Witness.ratio)

end WrittenOnTheWallII.GraphConjecture327
