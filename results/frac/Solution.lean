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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
Fractional alpha. This is defined as
$$
\max_x \sum_{v \in V} x_v
$$
subject to $0 \le x_v \le 1$ for all $v \in V$ and
$x_u + x_v \le 1$ whenever $(u, v)$ are connected by an edge.
-/
noncomputable def fractionalAlpha (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  sSup {(∑ i, x i) | (x : α → ℝ) (_ : ∀ v, x v ∈ Set.Icc 0 1)
    (_ : ∀ u v, G.Adj u v → x u + x v ≤ 1)}

omit [DecidableEq α]

private theorem sum_le_card_of_mem_Icc {x : α → ℝ} (hx : ∀ v, x v ∈ Set.Icc 0 1) :
    ∑ v, x v ≤ (Fintype.card α : ℝ) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_one] using
    Finset.sum_le_sum (s := Finset.univ) fun v _ => (hx v).2

/-- Every feasible assignment gives a lower bound on the fractional independence number. -/
theorem sum_le_fractionalAlpha {G : SimpleGraph α} [DecidableRel G.Adj] {x : α → ℝ}
    (hx : ∀ v, x v ∈ Set.Icc 0 1) (hadj : ∀ u v, G.Adj u v → x u + x v ≤ 1) :
    ∑ v, x v ≤ G.fractionalAlpha := by
  refine le_csSup ⟨(Fintype.card α : ℝ), ?_⟩ ⟨x, hx, hadj, rfl⟩
  rintro _ ⟨y, hy, -, rfl⟩
  exact sum_le_card_of_mem_Icc hy

/-- To bound the fractional independence number from above, it suffices to bound every
feasible assignment. -/
theorem fractionalAlpha_le_iff {G : SimpleGraph α} [DecidableRel G.Adj] {r : ℝ} :
    G.fractionalAlpha ≤ r ↔ ∀ x : α → ℝ, (∀ v, x v ∈ Set.Icc 0 1) →
      (∀ u v, G.Adj u v → x u + x v ≤ 1) → ∑ v, x v ≤ r := by
  constructor
  · exact fun h _ hx hadj => (sum_le_fractionalAlpha hx hadj).trans h
  · intro h
    refine csSup_le ⟨_, fun _ => 0, by simp, by simp, rfl⟩ ?_
    rintro _ ⟨x, hx, hadj, rfl⟩
    exact h x hx hadj

/-- The fractional independence number is at most the number of vertices. -/
theorem fractionalAlpha_le_card (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.fractionalAlpha ≤ (Fintype.card α : ℝ) :=
  fractionalAlpha_le_iff.mpr fun _ hx _ => sum_le_card_of_mem_Icc hx

/-- Giving each vertex weight one half is feasible for every graph. -/
theorem half_card_le_fractionalAlpha (G : SimpleGraph α) [DecidableRel G.Adj] :
    (Fintype.card α : ℝ) / 2 ≤ G.fractionalAlpha := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] using
    G.sum_le_fractionalAlpha (x := fun _ => 1 / 2)
      (fun _ => ⟨one_half_pos.le, one_half_lt_one.le⟩) (fun _ _ _ => (add_halves _).le)

/-- In a regular graph of positive degree, the edge constraints alone bound the sum of
the vertex weights by half the number of vertices. -/
theorem IsRegularOfDegree.sum_le_half_card_of_adj {G : SimpleGraph α} [DecidableRel G.Adj]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (hd : 0 < d) {x : α → ℝ}
    (hx : ∀ u v, G.Adj u v → x u + x v ≤ 1) :
    ∑ v, x v ≤ (Fintype.card α : ℝ) / 2 := by
  have hsum (y : α → ℝ) :
      (∑ u, ∑ _v ∈ G.neighborFinset u, y u) = d • ∑ u, y u := by
    simp only [Finset.sum_const, card_neighborFinset_eq_degree, hG.degree_eq, Finset.sum_nsmul]
  -- Sum over ordered adjacent pairs, then swap the two endpoints.
  have h : d • ∑ u, x u ≤ d • ∑ v, (1 - x v) := calc
    _ = ∑ u, ∑ _v ∈ G.neighborFinset u, x u := (hsum x).symm
    _ ≤ ∑ u, ∑ v ∈ G.neighborFinset u, (1 - x v) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
        le_sub_iff_add_le.mpr (hx u v ((G.mem_neighborFinset u v).mp hv))
    _ = ∑ v, ∑ _u ∈ G.neighborFinset v, (1 - x v) :=
      Finset.sum_comm' (by simp [adj_comm])
    _ = _ := hsum _
  rw [nsmul_le_nsmul_iff_right hd.ne', Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_one, le_sub_iff_add_le] at h
  rwa [le_div_iff₀ two_pos, mul_two]

/-- The fractional independence number of a regular graph of positive degree is half
the number of vertices. -/
theorem fractionalAlpha_eq_half_of_isRegularOfDegree {G : SimpleGraph α} [DecidableRel G.Adj]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.fractionalAlpha = (Fintype.card α : ℝ) / 2 := by
  refine le_antisymm (fractionalAlpha_le_iff.mpr ?_) G.half_card_le_fractionalAlpha
  exact fun _ _ hadj => hG.sum_le_half_card_of_adj hd hadj

end SimpleGraph
