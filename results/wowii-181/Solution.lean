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
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A 12-vertex counterexample to Written on the Wall II, Conjecture 181

The clique has three pairs of points. Each of the six independent vertices
corresponds to a block consisting of a pair and one point of the next pair.
Any two blocks meet. Every pair of points lies in a block and misses a block.
These properties control the square, bipartite subgraphs and spanning trees.
-/

namespace WrittenOnTheWallII.GraphConjecture181

open SimpleGraph

/-- The average degree, in `G²`, of the maximum-eccentricity vertices of `G²`. -/
noncomputable def squarePeripheryAverage {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ := by
  classical
  let square := graphSquare G
  let periphery := Finset.univ.filter fun v => v ∈ maxEccentricityVertices square
  exact (∑ v ∈ periphery, ((square.neighborFinset v).card : ℝ)) / periphery.card

namespace Twelve

abbrev Point := Fin 6
abbrev Vertex := Point ⊕ Point

/-- The six blocks are 012, 013, 234, 235, 450 and 451. -/
def incident (p i : Point) : Prop :=
  p.val / 2 = i.val / 2 ∨ p.val = (i.val + 2) % 6

instance (p i : Point) : Decidable (incident p i) := by
  unfold incident
  infer_instance

def adjacent : Vertex → Vertex → Prop
  | .inl p, .inl q => p ≠ q
  | .inl p, .inr i => incident p i
  | .inr i, .inl p => incident p i
  | .inr _, .inr _ => False

/-- The left summand is a clique, the right one an independent set. -/
def G : SimpleGraph Vertex where
  Adj := adjacent
  symm.symm x y := by cases x <;> cases y <;> simp [adjacent, ne_comm]
  loopless.irrefl x := by cases x <;> simp [adjacent]

instance : DecidableRel G.Adj := by
  intro x y
  change Decidable (adjacent x y)
  cases x <;> cases y <;> unfold adjacent <;> infer_instance

theorem order : Fintype.card Vertex = 12 := by decide

theorem commonPoint : ∀ x y : Vertex, ∃ p : Point,
    G.Adj x (.inl p) ∧ G.Adj y (.inl p) := by decide +kernel

theorem commonBlock : ∀ p q : Point, ∃ i : Point,
    incident p i ∧ incident q i := by decide +kernel

theorem undominated : ∀ x y : Vertex, ∃ z : Vertex,
    z ≠ x ∧ z ≠ y ∧ ¬G.Adj z x ∧ ¬G.Adj z y := by decide +kernel

theorem connected : G.Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, hx, hy⟩ := commonPoint x y
  exact hx.reachable.trans hy.symm.reachable

theorem square_eq_top : graphSquare G = ⊤ := by
  ext x y
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨p, hx, hy⟩ := commonPoint x y
  simpa using (Walk.cons hx (Walk.cons hy.symm .nil)).edist_le

theorem average : squarePeripheryAverage G = 11 := by
  classical
  have hn (x : Vertex) : (graphSquare G).neighborFinset x = {x}ᶜ := by
    ext y
    rw [mem_neighborFinset, square_eq_top]
    simp [ne_comm]
  unfold squarePeripheryAverage
  simp only [hn, Finset.card_compl, Finset.card_singleton, order, square_eq_top,
    maxEccentricityVertices, Set.mem_ofPred_eq, eccent_top, ediam_top, Finset.filter_true]
  norm_num [order]

theorem independence : 6 ≤ G.indepNum := by
  let s : Finset Vertex := Finset.univ.map Function.Embedding.inr
  have hs : G.IsIndepSet s := by
    rw [isIndepSet_iff]
    intro x hx y hy _
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact fun h => h
  simpa [s, Point] using hs.card_le_indepNum

/-- Two colors allow at most two clique vertices. If both occur, a common
block must be absent, since otherwise the induced subgraph has a triangle. -/
theorem bipartite_card (s : Finset Vertex) (hs : (G.induce s).IsBipartite) :
    s.card ≤ 7 := by
  obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G s).mp hs
  have hleft : s.toLeft.card ≤ 2 := by
    rw [← Fintype.card_fin 2, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun p => c (.inl p))
      (fun _ _ => Finset.mem_univ _) ?_
    intro p hp q hq heq
    by_contra hne
    exact hc _ (Finset.mem_toLeft.mp hp) _ (Finset.mem_toLeft.mp hq) hne heq
  rw [← Finset.card_toLeft_add_card_toRight]
  by_cases h : s.toLeft.card ≤ 1
  · have hr : s.toRight.card ≤ 6 := by simpa [Point] using s.toRight.card_le_univ
    omega
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge h)
  obtain ⟨i, hpi, hqi⟩ := commonBlock p q
  have hi : i ∉ s.toRight := by
    intro hi
    rw [Finset.mem_toLeft] at hp hq
    rw [Finset.mem_toRight] at hi
    have noTriangle : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by decide
    exact noTriangle _ _ _ (hc _ hp _ hq hpq) (hc _ hp _ hi hpi) (hc _ hq _ hi hqi)
  have hr : s.toRight.card < 6 := by simpa [Point] using Finset.card_lt_univ_of_notMem hi
  omega

theorem bipartite_bound : b G ≤ 7 := by
  have hb : G.largestInducedBipartiteSubgraphSize ≤ 7 := by
    refine csSup_le' ?_
    rintro _ ⟨s, hs, rfl⟩
    exact bipartite_card s hs
  unfold b
  exact_mod_cast hb

open scoped Classical in
/-- For any two proposed internal vertices, choose a vertex outside their
closed neighborhoods. The first step of a simple path from it to the first
proposal reaches a third internal vertex. -/
theorem internal (T : G.Subgraph) (hc : T.spanningCoe.Preconnected) (x y : Vertex) :
    ∃ v, T.degree v ≠ 1 ∧ v ≠ x ∧ v ≠ y := by
  obtain ⟨z, hzx, _, hnx, hny⟩ := undominated x y
  obtain ⟨p, hp⟩ := (hc z x).exists_isPath
  cases p with
  | nil => exact (hzx rfl).elim
  | @cons _ v _ hv p =>
    have hzv : G.Adj z v := T.adj_sub hv
    refine ⟨v, ?_, fun h => hnx (h ▸ hzv), fun h => hny (h ▸ hzv)⟩
    intro hd
    cases p with
    | nil => exact hnx hzv
    | @cons _ w _ hw tail =>
      have hu := Subgraph.degree_eq_one_iff_existsUnique_adj.mp hd
      have hwz : w = z := hu.unique hw (T.symm.symm _ _ hv)
      exact ((Walk.cons_isPath_iff _ _).mp hp).2 (by simp [← hwz])

open scoped Classical in
theorem leaves_card (T : G.Subgraph) (hs : T.IsSpanning) (ht : T.coe.IsTree) :
    (T.verts.toFinset.filter fun v => T.degree v = 1).card ≤ 9 := by
  let leaves := T.verts.toFinset.filter fun v => T.degree v = 1
  have hc := (T.spanningCoeEquivCoeOfSpanning hs).preconnected_iff.mpr ht.connected.preconnected
  have hmem (v : Vertex) (hd : T.degree v ≠ 1) : v ∈ leavesᶜ :=
    Finset.mem_compl.mpr fun h => hd (Finset.mem_filter.mp h).2
  obtain ⟨u, hu, _, _⟩ := internal T hc (.inl 0) (.inl 0)
  obtain ⟨v, hv, hvu, _⟩ := internal T hc u u
  obtain ⟨w, hw, hwu, hwv⟩ := internal T hc u v
  have h : 2 < leavesᶜ.card :=
    Finset.two_lt_card_iff.mpr ⟨w, v, u, hmem w hw, hmem v hv, hmem u hu, hwv, hwu, hvu⟩
  rw [Finset.card_compl, order] at h
  change leaves.card ≤ 9
  omega

theorem leaves_bound : Ls G ≤ 9 := by
  unfold Ls
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨T, ⟨hs, ht⟩, rfl⟩
  dsimp only
  exact_mod_cast leaves_card T hs ht

theorem counterexample :
    Ls G + b G < G.indepNum + squarePeripheryAverage G := by
  have hi : (6 : ℝ) ≤ G.indepNum := by exact_mod_cast independence
  linarith [leaves_bound, bipartite_bound, average]

end Twelve

/-- The proposed inequality fails even at order twelve. -/
theorem conjecture181_order12 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = 12 → G.Connected →
        Ls G + b G ≥ G.indepNum + squarePeripheryAverage G := by
  intro h
  exact Twelve.counterexample.not_ge (h _ Twelve.G Twelve.order Twelve.connected)

/-- Written on the Wall II, Conjecture 181. -/
theorem conjecture181 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
        Ls G + b G ≥ G.indepNum + squarePeripheryAverage G := by
  intro h
  exact conjecture181_order12 fun V _ _ _ G _ _ hc => h V G hc

end WrittenOnTheWallII.GraphConjecture181
