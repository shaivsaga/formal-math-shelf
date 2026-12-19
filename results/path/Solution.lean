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

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

end SimpleGraph

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The trivial paths, one at each vertex, form a path cover. -/
theorem isPathCover_singletons (G : SimpleGraph α) :
    G.IsPathCover (Finset.univ.image fun x : α => ({x} : Finset α)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.disjoint_singleton.mpr fun h => hne (by rw [h])
  · intro x hx
    exact Finset.mem_biUnion.mpr
      ⟨{x}, Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_singleton_self x⟩
  · intro s hs
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨x, x, .nil, .nil, by simp⟩

/-- The infimum defining the path cover number is attained, even for an empty graph. -/
theorem exists_min_pathCover (G : SimpleGraph α) :
    ∃ P : Finset (Finset α), P.card = G.pathCoverNumber ∧ G.IsPathCover P := by
  let P := Finset.univ.image fun x : α => ({x} : Finset α)
  exact Nat.sInf_mem (s := {k | ∃ Q : Finset (Finset α), Q.card = k ∧ G.IsPathCover Q})
    ⟨P.card, P, rfl, G.isPathCover_singletons⟩

/-- Any path cover gives an upper bound on the minimum. -/
theorem pathCoverNumber_le {G : SimpleGraph α} {P : Finset (Finset α)}
    (hP : G.IsPathCover P) : G.pathCoverNumber ≤ P.card := by
  exact Nat.sInf_le ⟨P, rfl, hP⟩

/-- A nonempty vertex set requires at least one path. -/
theorem pathCoverNumber_pos [Nonempty α] (G : SimpleGraph α) : 0 < G.pathCoverNumber := by
  obtain ⟨P, hcard, hP⟩ := G.exists_min_pathCover
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ x))
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨s, hs⟩

end SimpleGraph

namespace SimpleGraph

theorem pathCoverNumber_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) :
    G.pathCoverNumber = 1 ↔ ∃ (u v : α) (p : G.Walk u v), p.IsHamiltonian := by
  constructor
  · intro hone
    obtain ⟨P, hcard, hP⟩ := G.exists_min_pathCover
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hone)
    obtain ⟨u, v, p, hp, rfl⟩ := hP.2.2 s (Finset.mem_singleton_self s)
    refine ⟨u, v, p, fun x => List.count_eq_one_of_mem hp.support_nodup ?_⟩
    simpa using hP.2.1 (Finset.mem_univ x)
  · rintro ⟨u, v, p, hp⟩
    have hP : G.IsPathCover {Finset.univ} := by
      refine ⟨by simp, by simp, ?_⟩
      intro s hs
      exact ⟨u, v, p, hp.isPath, (Finset.mem_singleton.mp hs).trans hp.toFinset_support.symm⟩
    exact Nat.le_antisymm ((pathCoverNumber_le hP).trans_eq (Finset.card_singleton _))
      G.pathCoverNumber_pos

end SimpleGraph
