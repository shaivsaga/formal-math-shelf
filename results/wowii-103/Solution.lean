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
module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The least counterexample order for Written on the Wall II, Conjecture 103

This adaptation adds a distance estimate and the lower bound on counterexample
order to the known 11-vertex graph and negative answer from Formal Conjectures.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture103

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

section Distance

private theorem bipartite_bound [Fintype V] (S : Finset V)
    (hS : (G.induce S).IsBipartite) : S.card ≤ G.largestInducedBipartiteSubgraphSize := by
  unfold largestInducedBipartiteSubgraphSize
  exact le_csSup ⟨Fintype.card V, fun _ ⟨T, _, ht⟩ => ht ▸ T.card_le_univ⟩ ⟨S, hS, rfl⟩

/-- Two disjoint independent sets give the two color classes of an induced
bipartite subgraph. -/
private theorem add_independent [Fintype V] [DecidableEq V] {A S : Finset V}
    (ha : G.IsIndepSet A) (hs : G.IsIndepSet S) (hd : ∀ x ∈ S, x ∉ A) :
    A.card + S.card ≤ G.largestInducedBipartiteSubgraphSize := by
  have hdis : Disjoint A S := Finset.disjoint_left.mpr fun x hx h => hd x h hx
  rw [← Finset.card_union_of_disjoint hdis]
  apply bipartite_bound
  refine (G.induce_isBipartite_iff_exists_coloring _).mpr
    ⟨fun x => if x ∈ A then 0 else 1, ?_⟩
  intro u hu v hv e
  rw [Finset.mem_union] at hu hv
  by_cases hua : u ∈ A
  · have hva : v ∉ A := fun h => ha hua h e.ne e
    simp [hua, hva]
  · have hva : v ∈ A := hv.resolve_right fun h => hs (hu.resolve_left hua) h e.ne e
    simp [hua, hva]

/-- From every third edge on a shortest walk choose an endpoint outside `A`.
The chosen vertices are independent, since their distances from the start
differ by at least two. -/
private theorem spaced_vertices [DecidableEq V] {A : Finset V} (ha : G.IsIndepSet A)
    {x y : V} (p : G.Walk x y) (hp : p.length = G.dist x y)
    (k : ℕ) (hk : ∀ i < k, 3 * i < p.length) :
    ∃ S : Finset V, S.card = k ∧ G.IsIndepSet S ∧
      ∀ z ∈ S, z ∉ A ∧ G.dist x z + 1 < 3 * k := by
  have layer (i : ℕ) (hi : i ≤ p.length) : G.dist x (p.getVert i) = i := by
    rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_take i), p.take_length, inf_eq_left.mpr hi]
  have outside (i : ℕ) (hi : i < p.length) :
      ∃ w ∉ A, i ≤ G.dist x w ∧ G.dist x w ≤ i + 1 := by
    by_cases h : p.getVert i ∈ A
    · have e := p.adj_getVert_succ hi
      refine ⟨p.getVert (i + 1), fun h' => ha h h' e.ne e, ?_⟩
      rw [layer (i + 1) hi]
      omega
    · refine ⟨p.getVert i, h, ?_⟩
      rw [layer i hi.le]
      omega
  induction k with
  | zero => exact ⟨∅, rfl, by simp [IsIndepSet], by simp⟩
  | succ k ih =>
    obtain ⟨S, hsize, hs, hprev⟩ := ih fun i hi => hk i (by omega)
    obtain ⟨w, hw, hlo, hhi⟩ := outside (3 * k) (hk k (by omega))
    have hwS : w ∉ S := by
      intro h
      have := (hprev w h).2
      omega
    refine ⟨insert w S, by rw [Finset.card_insert_of_notMem hwS, hsize], ?_, ?_⟩
    · rw [Finset.coe_insert]
      apply hs.insert
      intro z hz _
      have hsep := (hprev z hz).2
      have hn : ¬G.Adj z w := by
        intro e
        have := e.diff_dist_adj (u := x)
        omega
      exact ⟨fun e => hn e.symm, hn⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨hw, by omega⟩
      · obtain ⟨hne, hd⟩ := hprev z hz
        exact ⟨hne, by omega⟩

/-- In a connected graph every distance is bounded by three times `b − α`. -/
theorem dist_le_three_mul_gap [Fintype V] [DecidableEq V] (hc : G.Connected) (x y : V) :
    G.dist x y ≤ 3 * (G.largestInducedBipartiteSubgraphSize - G.indepNum) := by
  obtain ⟨A, hA⟩ := maximumIndepSet_exists (G := G)
  have ha := maximumIndepSet_card_eq_indepNum A hA
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  by_contra! h
  obtain ⟨S, hsize, hs, hout⟩ := spaced_vertices hA.isIndepSet p hp
    (G.largestInducedBipartiteSubgraphSize - G.indepNum + 1) (by
      intro i hi
      omega)
  have := add_independent hA.isIndepSet hs fun z hz => (hout z hz).1
  omega

/-- A nontrivial connected graph has positive gap. -/
theorem indepNum_lt_bipartiteSize [Fintype V] [DecidableEq V] [Nontrivial V] (hc : G.Connected) :
    G.indepNum < G.largestInducedBipartiteSubgraphSize := by
  obtain ⟨x, y, hne⟩ := exists_pair_ne V
  have hpos := hc.pos_dist_of_ne hne
  have hdist := dist_le_three_mul_gap hc x y
  omega

end Distance

section GapOne

variable [Fintype V] [DecidableEq V] {A : Finset V}

/-- When the gap is one the vertices outside a maximum independent set form a clique. -/
private theorem outside_adj (ha : G.IsIndepSet A)
    (hg : G.largestInducedBipartiteSubgraphSize ≤ A.card + 1)
    {x y : V} (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) : G.Adj x y := by
  by_contra hn
  have hi : G.IsIndepSet (↑({x, y} : Finset V) : Set V) := by
    rw [Finset.coe_insert, Finset.coe_singleton, isIndepSet_iff, Set.pairwise_pair]
    exact fun _ => ⟨hn, fun e => hn e.symm⟩
  have := add_independent ha hi (by simp [hx, hy])
  rw [Finset.card_pair hne] at this
  omega

/-- Two outside vertices must have a common neighbor in `A`. Otherwise give
`x` color zero, and give `y` and all of `x`'s neighbors color one. -/
private theorem common_neighbor (ha : G.IsIndepSet A)
    (hg : G.largestInducedBipartiteSubgraphSize ≤ A.card + 1)
    {x y : V} (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) :
    ∃ z ∈ A, G.Adj x z ∧ G.Adj y z := by
  classical
  by_contra hn
  let S := insert x (insert y A)
  let c (z : V) : Fin 2 := if z = y ∨ G.Adj x z then 1 else 0
  have cx : c x = 0 := by simp [c, hne]
  have cy : c y = 1 := by simp [c]
  have nx {z : V} (e : G.Adj x z) : c z = 1 := by simp [c, e]
  have ny {z : V} (hz : z ∈ S) (e : G.Adj y z) : c z = 0 := by
    have h : ¬ G.Adj x z := by
      intro ex
      have ha' : z ∈ A := by simpa [S, ex.ne.symm, e.ne.symm] using hz
      exact hn ⟨z, ha', ex, e⟩
    simp [c, h, e.ne.symm]
  have hb : (G.induce S).IsBipartite := by
    refine (G.induce_isBipartite_iff_exists_coloring S).mpr ⟨c, ?_⟩
    intro u hu v hv e
    have hu' : u = x ∨ u = y ∨ u ∈ A := by simpa [S] using hu
    have hv' : v = x ∨ v = y ∨ v ∈ A := by simpa [S] using hv
    rcases hu' with rfl | rfl | huA
    · simp [cx, nx e]
    · simp [cy, ny hv e]
    rcases hv' with rfl | rfl | hvA
    · simp [cx, nx e.symm]
    · simp [cy, ny hu e.symm]
    · exact (ha huA hvA e.ne e).elim
  have hs := bipartite_bound S hb
  have hsize : S.card = A.card + 2 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simp [hne, hx]), Finset.card_insert_of_notMem hy]
  omega

/-- At gap one there are at least three vertices of eccentricity at most two,
unless all vertices already have this property. -/
private theorem central_vertices [Nontrivial V] (hc : G.Connected) (ha : G.IsIndepSet A)
    (hg : G.largestInducedBipartiteSubgraphSize ≤ A.card + 1) :
    ∃ C : Finset V, (C = Finset.univ ∨ 3 ≤ C.card) ∧
      ∀ x ∈ C, (G.eccent x).toNat ≤ 2 := by
  let B := Aᶜ
  -- Every vertex lies on or next to the outside clique.
  have cover (x : V) : ∃ y ∈ B, G.dist x y ≤ 1 := by
    by_cases hx : x ∈ A
    · obtain ⟨y, e⟩ := hc.preconnected.exists_adj_of_nontrivial x
      exact ⟨y, Finset.mem_compl.mpr (fun hy => ha hx hy e.ne e), (dist_eq_one_iff_adj.mpr e).le⟩
    · exact ⟨x, Finset.mem_compl.mpr hx, by simp⟩
  have two (x : V) (hx : ∀ y ∈ B, G.dist x y ≤ 1) : (G.eccent x).toNat ≤ 2 := by
    obtain ⟨z, hz⟩ := exists_edist_eq_eccent_of_finite (G := G) x
    obtain ⟨y, hy, hzy⟩ := cover z
    rw [dist_comm] at hzy
    rw [← hz]
    change G.dist x z ≤ 2
    exact (hc.dist_triangle (v := y)).trans (Nat.add_le_add (hx y hy) hzy)
  have central (x : V) (hx : x ∈ B) : (G.eccent x).toNat ≤ 2 := by
    apply two
    intro y hy
    rcases eq_or_ne x y with rfl | hne
    · simp
    · exact (dist_eq_one_iff_adj.mpr
        (outside_adj ha hg (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy) hne)).le
  by_cases hsmall : B.card ≤ 1
  · -- The star case.
    refine ⟨Finset.univ, Or.inl rfl, fun x _ => two x ?_⟩
    intro y hy
    obtain ⟨z, hz, h⟩ := cover x
    exact (Finset.card_le_one_iff.mp hsmall hz hy) ▸ h
  by_cases hpair : B.card = 2
  · obtain ⟨x, y, hne, heq⟩ := Finset.card_eq_two.mp hpair
    have hx : x ∈ B := by simp [heq]
    have hy : y ∈ B := by simp [heq]
    obtain ⟨z, hz, ex, ey⟩ :=
      common_neighbor ha hg (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy) hne
    have hzB : z ∉ B := by simp [B, hz]
    refine ⟨insert z B, Or.inr (by rw [Finset.card_insert_of_notMem hzB, hpair]), ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · apply two
      intro t ht
      simp only [heq, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (dist_eq_one_iff_adj.mpr ex.symm).le
      · exact (dist_eq_one_iff_adj.mpr ey.symm).le
    · exact central w hw
  · exact ⟨B, Or.inr (by omega), central⟩

end GapOne

section Average

variable [Fintype V] [DecidableEq V] [Nontrivial V]

omit [Nontrivial V] in
private theorem eccent_le_three_mul_gap (hc : G.Connected) (x : V) :
    (G.eccent x).toNat ≤ 3 * (G.largestInducedBipartiteSubgraphSize - G.indepNum) := by
  obtain ⟨y, hy⟩ := exists_edist_eq_eccent_of_finite (G := G) x
  rw [← hy]
  exact dist_le_three_mul_gap hc x y

/-- At gap one, every eccentricity is at most three. At least three of them
are at most two, or all are at most two when the graph is smaller. -/
theorem sum_eccent_of_gap_one (hc : G.Connected)
    (hg : G.largestInducedBipartiteSubgraphSize = G.indepNum + 1) :
    (∑ x : V, (G.eccent x).toNat) + min 3 (Fintype.card V) ≤ 3 * Fintype.card V := by
  obtain ⟨A, hA⟩ := maximumIndepSet_exists (G := G)
  have hsize := maximumIndepSet_card_eq_indepNum A hA
  obtain ⟨C, hcard, hcentral⟩ := central_vertices hc hA.isIndepSet (by omega)
  have hmin : min 3 (Fintype.card V) ≤ C.card := by
    rcases hcard with rfl | h
    · rw [Finset.card_univ]
      exact min_le_right ..
    · exact (min_le_left ..).trans h
  calc
    _ ≤ (∑ x : V, (G.eccent x).toNat) + C.card := Nat.add_le_add_left hmin _
    _ = ∑ x : V, ((G.eccent x).toNat + if x ∈ C then 1 else 0) := by
      simp [Finset.sum_add_distrib]
    _ ≤ ∑ _x : V, 3 := by
      apply Finset.sum_le_sum
      intro x _
      split
      · exact Nat.succ_le_succ (hcentral x ‹_›)
      · have := eccent_le_three_mul_gap hc x
        omega
    _ = 3 * Fintype.card V := by simp [Nat.mul_comm]

private theorem small_average (hc : G.Connected)
    (hg : G.largestInducedBipartiteSubgraphSize = G.indepNum + 1)
    (hn : Fintype.card V ≤ 10) : G.averageEccentricity ≤ 27 / 10 := by
  have hs := sum_eccent_of_gap_one hc hg
  have hm : (∑ x : V, (G.eccent x).toNat) * 10 ≤ 27 * Fintype.card V := by omega
  unfold averageEccentricity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast hm

private theorem average_le_three_mul_gap (hc : G.Connected) :
    G.averageEccentricity ≤ 3 * ((G.largestInducedBipartiteSubgraphSize - G.indepNum : ℕ) : ℝ) := by
  let k := G.largestInducedBipartiteSubgraphSize - G.indepNum
  have hsum : (∑ x : V, (G.eccent x).toNat) ≤ (3 * k) * Fintype.card V := by
    calc
      _ ≤ ∑ _x : V, 3 * k := Finset.sum_le_sum fun x _ => eccent_le_three_mul_gap hc x
      _ = _ := by simp [Nat.mul_comm]
  unfold averageEccentricity
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hsum

/-- The exponential bound needed for the logarithm from gap two onward. -/
private theorem three_mul_le_exp (k : ℕ) (hk : 2 ≤ k) : 3 * (k : ℝ) ≤ Real.exp k := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  | succ k hk ih =>
    rw [Nat.cast_add, Nat.cast_one, Real.exp_add]
    have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.exp_one_gt_two, Real.exp_pos (k : ℝ)]

/-- For gap at least two there is no order restriction. At gap one the average
is at most 2.7 when there are at most ten vertices. -/
theorem inequality_of_small_order_or_large_gap (hc : G.Connected)
    (h : Fintype.card V ≤ 10 ∨ G.indepNum + 2 ≤ G.largestInducedBipartiteSubgraphSize) :
    (G.indepNum : ℝ) ≤ ⌊b G - Real.log (averageEccentricity G)⌋ := by
  let k := G.largestInducedBipartiteSubgraphSize - G.indepNum
  have hlt := indepNum_lt_bipartiteSize hc
  have hbound : G.averageEccentricity ≤ Real.exp (k : ℝ) := by
    by_cases hone : k = 1
    · rw [hone, Nat.cast_one]
      have hg : G.largestInducedBipartiteSubgraphSize = G.indepNum + 1 := by
        unfold k at hone
        omega
      exact (small_average hc hg (by omega)).trans
        (le_trans (by norm_num) Real.exp_one_gt_d9.le)
    · have hk : 2 ≤ k := by
        unfold k at *
        omega
      exact (average_le_three_mul_gap hc).trans (three_mul_le_exp k hk)
  have hlog : Real.log G.averageEccentricity ≤ (k : ℝ) := by
    have hn : 0 ≤ G.averageEccentricity := by
      unfold averageEccentricity
      positivity
    rcases hn.eq_or_lt with hzero | hpos
    · rw [← hzero, Real.log_zero]
      positivity
    · exact (Real.log_le_iff_le_exp hpos).mpr hbound
  -- The independence number is an integer, so the bound survives taking the floor.
  have heq : (k : ℝ) = b G - G.indepNum := Nat.cast_sub hlt.le
  have hfloor : (G.indepNum : ℤ) ≤ ⌊b G - Real.log (averageEccentricity G)⌋ := by
    rw [Int.le_floor, Int.cast_natCast]
    linarith
  exact_mod_cast hfloor

/-- The proposed inequality holds for every connected nontrivial graph on at most ten vertices. -/
theorem inequality_of_card_le_ten (hc : G.Connected) (hn : Fintype.card V ≤ 10) :
    (G.indepNum : ℝ) ≤ ⌊b G - Real.log (averageEccentricity G)⌋ :=
  inequality_of_small_order_or_large_gap hc (Or.inl hn)

end Average

/-! ## The known 11-vertex example

The graph, connectivity check, eccentricity computation and logarithm estimates
below are adapted from the Formal Conjectures Authors' GraphConjecture103.lean.
The two extremal cardinalities follow from a triangle and nine independent vertices.
-/

/-- The 11-vertex counterexample: a triangle with four leaves on each of two vertices. -/
abbrev wowii103Counterexample : SimpleGraph (Fin 11) :=
  SimpleGraph.fromEdgeSet {
    s(0, 1), s(0, 2), s(1, 2),
    s(0, 3), s(0, 4), s(0, 5), s(0, 6),
    s(1, 7), s(1, 8), s(1, 9), s(1, 10)
  }

/-- The counterexample is connected. -/
theorem wowii103Counterexample_connected : wowii103Counterexample.Connected := by
  decide

/-- The vertices other than 0 and 1 form an independent set. The triangle
on 0, 1 and 2 prevents a two-coloring of the whole graph. -/
private theorem witness_numbers :
    wowii103Counterexample.indepNum = 9 ∧
    wowii103Counterexample.largestInducedBipartiteSubgraphSize = 10 := by
  have hi : 9 ≤ wowii103Counterexample.indepNum := by
    have hind : wowii103Counterexample.IsIndepSet
        (↑({2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11)) : Set (Fin 11)) := by decide
    exact (show 9 ≤ ({2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11)).card by decide).trans
      hind.card_le_indepNum
  have hb : wowii103Counterexample.largestInducedBipartiteSubgraphSize ≤ 10 := by
    unfold largestInducedBipartiteSubgraphSize
    apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      exact (induce_isBipartite_iff_exists_coloring _ _).mpr ⟨fun _ => 0, by simp⟩
    rintro n ⟨S, hS, rfl⟩
    by_contra! hlarge
    have hall : S = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    subst S
    obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring _ _).mp hS
    have triangle : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by decide
    exact triangle (c 0) (c 1) (c 2)
      (hc 0 (by simp) 1 (by simp) (by decide))
      (hc 0 (by simp) 2 (by simp) (by decide))
      (hc 1 (by simp) 2 (by simp) (by decide))
  have := indepNum_lt_bipartiteSize wowii103Counterexample_connected
  omega

theorem wowii103Counterexample_indepNum : wowii103Counterexample.indepNum = 9 :=
  witness_numbers.1

theorem wowii103Counterexample_bipartiteSize :
    wowii103Counterexample.largestInducedBipartiteSubgraphSize = 10 :=
  witness_numbers.2

/-- The counterexample has average eccentricity $30/11$. -/
theorem wowii103Counterexample_averageEccentricity :
    averageEccentricity wowii103Counterexample = 30 / 11 := by
  unfold averageEccentricity
  have hsum : (∑ v : Fin 11, (wowii103Counterexample.eccent v).toNat) = 30 := by
    simp_rw [eccent_eq_computable wowii103Counterexample wowii103Counterexample_connected]
    decide
  rw [hsum]
  norm_num

/-- The logarithm of the counterexample's average eccentricity lies strictly between one and two. -/
theorem one_lt_log_thirty_eleven_and_lt_two :
    1 < Real.log (30 / 11 : ℝ) ∧ Real.log (30 / 11 : ℝ) < 2 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  · exact (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans (by norm_num)

/-- The proposed upper bound is eight, while the independent set has size nine. -/
theorem wowii103Counterexample_fails :
    ¬ (wowii103Counterexample.indepNum : ℝ) ≤
      ⌊b wowii103Counterexample - Real.log (averageEccentricity wowii103Counterexample)⌋ := by
  intro hbad
  rw [wowii103Counterexample_indepNum, b, wowii103Counterexample_bipartiteSize,
    wowii103Counterexample_averageEccentricity] at hbad
  have hfloor : ⌊(10 : ℝ) - Real.log (30 / 11 : ℝ)⌋ = (8 : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith [one_lt_log_thirty_eleven_and_lt_two.1,
      one_lt_log_thirty_eleven_and_lt_two.2]
  norm_num [hfloor] at hbad

/-- The least order of a counterexample to WOWII 103 is exactly eleven. -/
theorem least_counterexample_order :
    IsLeast {n : ℕ | ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α)
      (G : SimpleGraph α), Fintype.card α = n ∧ G.Connected ∧
      ¬ (G.indepNum : ℝ) ≤ ⌊b G - Real.log (averageEccentricity G)⌋} 11 := by
  constructor
  · exact ⟨Fin 11, inferInstance, inferInstance, inferInstance, wowii103Counterexample,
      Fintype.card_fin _, wowii103Counterexample_connected, wowii103Counterexample_fails⟩
  · rintro n ⟨α, hfin, heq, hnt, G, rfl, hc, hbad⟩
    by_contra! hsmall
    exact hbad (inequality_of_card_le_ten hc (by omega))

/-- The original negated conjecture with its upstream quantifiers. -/
theorem conjecture103 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) (_h : G.Connected),
      (G.indepNum : ℝ) ≤ ⌊b G - Real.log (averageEccentricity G)⌋ := by
  intro h
  exact wowii103Counterexample_fails
    (h (Fin 11) wowii103Counterexample wowii103Counterexample_connected)

end WrittenOnTheWallII.GraphConjecture103
