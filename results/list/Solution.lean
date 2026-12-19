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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Order.Lattice.Nat
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degeneracy

@[expose] public section

/-!
# List colourings

`IsKChoosable G k` says that `G` is $k$-choosable, and `listChromaticNumber G` is the list
chromatic number (choice number) $\chi_L(G)$ of Erdős, Rubin and Taylor.

## References

* P. Erdős, A. L. Rubin and H. Taylor, *Choosability in graphs*. Proceedings of the West Coast
  Conference on Combinatorics, Graph Theory and Computing (1979), Congress. Numer. XXVI (1980),
  125-157.
-/

namespace SimpleGraph

/--
A graph $G$ is $k$-choosable if for any assignment of a list of $k$ colours to each vertex of $G$
(perhaps different lists for different vertices) a colouring of each vertex by a colour on its list
can be chosen such that adjacent vertices receive distinct colours.
-/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/--
The list chromatic number $\chi_L(G)$, defined to be the minimal $k$ such that $G$ is
$k$-choosable. It is `0` if $G$ is not $k$-choosable for any $k$, which can only happen for an
infinite graph.
-/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

/-- A $k$-choosable graph is $k$-colourable: give every vertex the list $\{0, \ldots, k-1\}$. -/
theorem IsKChoosable.colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : G.IsKChoosable k) :
    G.Colorable k := by
  obtain ⟨C, hC⟩ := h (fun _ => Finset.range k) (fun _ => Finset.card_range k)
  exact ⟨Coloring.mk (fun v => ⟨C v, Finset.mem_range.1 (hC v)⟩)
    fun hab heq => C.valid hab (congrArg Fin.val heq)⟩

end SimpleGraph



namespace SimpleGraph

theorem exists_list_coloring_on_finset {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (h : G.IsDegenerate r) (L : V → Finset ℕ) (hL : ∀ v, (L v).card = r + 1)
    (s : Finset V) :
    ∃ C : V → ℕ, (∀ v ∈ s, C v ∈ L v) ∧
      (∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → C x ≠ C y) := by
  classical
  induction s using Finset.eraseInduction with | _ s ih =>
    obtain rfl | hs := s.eq_empty_or_nonempty
    · exact ⟨fun _ ↦ 0, by simp⟩
    obtain ⟨v, hv, hdeg⟩ := h s hs
    obtain ⟨c, hcL, hc⟩ := ih v hv
    have hlt : ((G.neighborsWithin s v).image c).card < (L v).card := by
      calc
        ((G.neighborsWithin s v).image c).card ≤ (G.neighborsWithin s v).card :=
          Finset.card_image_le
        _ ≤ r := hdeg
        _ < r + 1 := Nat.lt_succ_self r
        _ = (L v).card := (hL v).symm
    obtain ⟨a, haL, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have fresh {w : V} (hw : w ∈ s) (hvw : G.Adj v w) : c w ≠ a := by
      intro hcw
      apply ha
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hvw⟩, hcw⟩
    refine ⟨Function.update c v a, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · subst w
        simpa [Function.update_self] using haL
      · rw [Function.update_of_ne hwv]
        exact hcL w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    · intro x y hx hy hxy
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

theorem IsDegenerate.isKChoosable {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    (h : G.IsDegenerate r) : G.IsKChoosable (r + 1) := by
  classical
  let _ := Fintype.ofFinite V
  intro L hL
  obtain ⟨C, hCL, hC⟩ := exists_list_coloring_on_finset h L hL Finset.univ
  refine ⟨Coloring.mk C ?_ , ?_⟩
  · intro x y hxy heq
    exact hC (Finset.mem_univ _) (Finset.mem_univ _) hxy heq
  · intro v
    exact hCL v (Finset.mem_univ _)

end SimpleGraph
