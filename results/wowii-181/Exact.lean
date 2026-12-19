import Solution

/-!
# Exact invariants of the twelve-vertex witness

The one-sided estimates in Solution already prove both conjecture statements.
Here we show that each estimate is sharp.
-/

namespace WrittenOnTheWallII.GraphConjecture181.Twelve

open SimpleGraph

/-- Matching point i with block i partitions the vertices into six edges. -/
theorem independence_eq : G.indepNum = 6 := by
  apply le_antisymm _ independence
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let f : Vertex → Point := Sum.elim id id
  have h : ∀ u v : Vertex, f u = f v → u = v ∨ G.Adj u v := by
    unfold f
    decide +kernel
  rw [← hs.card_eq, ← Fintype.card_fin 6, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  intro u hu v hv heq
  by_contra hne
  exact (G.isIndepSet_iff.mp hs.isIndepSet) hu hv hne ((h u v heq).resolve_left hne)

/-- All six blocks together with a single point induce a bipartite subgraph. -/
theorem bipartite_eq : b G = 7 := by
  apply le_antisymm bipartite_bound
  let s : Finset Vertex := insert (.inl 0) (Finset.univ.map Function.Embedding.inr)
  have hs : (G.induce s).IsBipartite := by
    apply (induce_isBipartite_iff_exists_coloring G s).mpr
    refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩
    unfold s
    decide +kernel
  have lower : 7 ≤ G.largestInducedBipartiteSubgraphSize := by
    refine le_csSup ?_ ⟨s, hs, ?_⟩
    · exact ⟨7, fun _ ⟨t, ht, h⟩ => h ▸ bipartite_card t ht⟩
    · unfold s
      decide
  unfold b
  exact_mod_cast lower

/-- Join the even points to point 2, and attach every other vertex to
the even point in its pair. The loop at the root is omitted by fromRel. -/
def parent : Vertex → Vertex
  | .inl p => .inl (if p.val % 2 = 0 then 2 else p - 1)
  | .inr i => .inl (if i.val % 2 = 0 then i else i - 1)

def branches : SimpleGraph Vertex := fromRel fun x y => parent x = y

instance : DecidableRel branches.Adj := by unfold branches; infer_instance

theorem branches_le : branches ≤ G := by
  change ∀ ⦃x y⦄, branches.Adj x y → G.Adj x y
  decide +kernel

theorem branches_connected : branches.Connected := by
  have h : ∀ x : Vertex, x = .inl 2 ∨ branches.Adj (.inl 2) x ∨
      ∃ y, branches.Adj (.inl 2) y ∧ branches.Adj y x := by decide +kernel
  refine (connected_iff_exists_forall_reachable branches).mpr ⟨.inl 2, fun x => ?_⟩
  rcases h x with rfl | hx | ⟨y, hy, hx⟩
  · exact .rfl
  · exact hx.reachable
  · exact hy.reachable.trans hx.reachable

/-- Outside points 0, 2 and 4 every vertex has a unique possible neighbor
in the displayed connected subgraph, so it is a leaf in any spanning tree of it. -/
theorem leaves_eq : Ls G = 9 := by
  classical
  apply le_antisymm leaves_bound
  let centers : Finset Vertex := {.inl 0, .inl 2, .inl 4}
  have unique : ∀ x ∉ centers, ∀ y, branches.Adj x y → y = parent x := by
    unfold centers
    decide +kernel
  obtain ⟨T, hsub, ht⟩ := branches_connected.exists_isTree_le
  let U := G.toSubgraph T (hsub.trans branches_le)
  have hu : U.IsSpanning := toSubgraph.isSpanning _ _
  have htree : U.coe.IsTree := (U.spanningCoeEquivCoeOfSpanning hu).isTree_iff.mp ht
  have hleaves : centersᶜ ⊆ U.verts.toFinset.filter fun x => U.degree x = 1 := by
    intro x hx
    obtain ⟨y, hy⟩ := ht.connected.preconnected.exists_adj_of_nontrivial x
    refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (hu x), ?_⟩
    apply Subgraph.degree_eq_one_iff_existsUnique_adj.mpr
    have h := unique x (Finset.mem_compl.mp hx)
    exact ⟨y, hy, fun z hz => (h z (hsub hz)).trans (h y (hsub hy)).symm⟩
  have hc : centersᶜ.card = 9 := by
    rw [Finset.card_compl, order]
    unfold centers
    decide
  unfold Ls
  refine le_csSup_of_le ?_ ⟨U, ⟨hu, htree⟩, rfl⟩ ?_
  · refine ⟨9, ?_⟩
    rintro _ ⟨S, ⟨hS, hs⟩, rfl⟩
    dsimp only
    exact_mod_cast leaves_card S hS hs
  · dsimp only
    exact_mod_cast (hc ▸ Finset.card_le_card hleaves :
      9 ≤ (U.verts.toFinset.filter fun x => U.degree x = 1).card)

theorem exact_values :
    Fintype.card Vertex = 12 ∧ G.Connected ∧ Ls G = 9 ∧ b G = 7 ∧
      G.indepNum = 6 ∧ squarePeripheryAverage G = 11 :=
  ⟨order, connected, leaves_eq, bipartite_eq, independence_eq, average⟩

end WrittenOnTheWallII.GraphConjecture181.Twelve
