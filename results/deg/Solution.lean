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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Graph degeneracy

A graph is $r$-degenerate if each nonempty finite vertex set contains a vertex with at most
$r$ neighbours in that set.
-/

namespace SimpleGraph

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

@[simp]
lemma neighborsWithin_empty {V : Type*} (H : SimpleGraph V) (v : V) :
    H.neighborsWithin ∅ v = ∅ := by
  simp [neighborsWithin]

@[simp]
lemma isDegenerate_bot {V : Type*} (r : ℕ) : (⊥ : SimpleGraph V).IsDegenerate r := by
  intro s hs
  obtain ⟨v, hv⟩ := hs
  exact ⟨v, hv, by simp [neighborsWithin]⟩

/-- Every finite vertex set of an `r`-degenerate graph admits a proper coloring with
`r + 1` colors, even when the ambient graph is infinite. -/
theorem exists_coloring_on_finset_of_isDegenerate {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (h : G.IsDegenerate r) (s : Finset V) :
    ∃ c : V → Fin (r + 1), ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → c x ≠ c y := by
  classical
  induction s using Finset.eraseInduction with | _ s ih
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact ⟨fun _ ↦ 0, by simp⟩
  obtain ⟨v, hv, hdeg⟩ := h s hs
  obtain ⟨c, hc⟩ := ih v hv
  have hlt : ((G.neighborsWithin s v).image c).card <
      (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans hdeg)
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have fresh {w : V} (hw : w ∈ s) (hvw : G.Adj v w) : c w ≠ a :=
    fun he ↦ ha (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hvw⟩, he⟩)
  refine ⟨Function.update c v a, ?_⟩
  intro x y hx hy hxy
  by_cases hxv : x = v
  · subst x
    rw [Function.update_self, Function.update_of_ne hxy.ne']
    exact (fresh hy hxy).symm
  rw [Function.update_of_ne hxv]
  by_cases hyv : y = v
  · subst y
    rw [Function.update_self]
    exact fresh hx hxy.symm
  rw [Function.update_of_ne hyv]
  exact hc (Finset.mem_erase.mpr ⟨hxv, hx⟩) (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy

/-- A finite `r`-degenerate graph is `(r + 1)`-colorable. -/
theorem IsDegenerate.colorable {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    (h : G.IsDegenerate r) : G.Colorable (r + 1) := by
  let := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := exists_coloring_on_finset_of_isDegenerate h Finset.univ
  exact ⟨Coloring.mk c fun hxy ↦ hc (Finset.mem_univ _) (Finset.mem_univ _) hxy⟩

end SimpleGraph
