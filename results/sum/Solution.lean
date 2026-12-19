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

public import FormalConjecturesForMathlib.Algebra.Group.Indicator
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

/-!
# Convolution of Functions on ℕ

This file defines the sum (`∗`) convolution of functions `ℕ → R`.

## Main Definitions
* `AdditiveCombinatorics.sumConv`: The sum convolution `f ∗ g`.


## Notation

* `f ∗ g` for `sumConv f g`.

## TODO

* `f ∘ g` for `diffConv f g`.
-/


namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution of two functions `f, g : ℕ → R`, also known as the Cauchy product.
`(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

infixl:70 " ∗ " => sumConv

/-- The number of sum representations is the sum convolution of `A`'s indicator
function with itself: $1_A\ast 1_A(n)$. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := (𝟙_A ∗ 𝟙_A)

open scoped Classical in
@[simp]
lemma sumRep_def (A : Set ℕ) (n : ℕ) :
    sumRep A n = ((antidiagonal n).filter (fun (p : ℕ × ℕ) ↦ p.1 ∈ A ∧ p.2 ∈ A)).card := by
  simp only [sumRep, sumConv, indicatorOne, indicator, mul_ite, mul_one, mul_zero]
  push_cast [← ite_and, card_filter, and_comm]
  congr!

open PowerSeries

theorem sumRep_eq_powerSeries_coeff (A : Set ℕ) (n : ℕ) : (sumRep A n : ℕ) =
    ((PowerSeries.mk (𝟙_A)) * (PowerSeries.mk (𝟙_A)) : PowerSeries ℕ).coeff n := by
  simp [sumRep, sumConv, indicatorOne, indicator, PowerSeries.coeff_mul, PowerSeries.coeff_mk]

open scoped Classical in
/-- Each representation with distinct summands is counted in both orders. The diagonal
contributes exactly one representation when `n` is twice an element of `A`. -/
theorem sumRep_eq_twice_add_diagonal (A : Set ℕ) (n : ℕ) :
    sumRep A n =
      2 * ((antidiagonal n).filter (fun (p : ℕ × ℕ) ↦ (p.1 ∈ A ∧ p.2 ∈ A) ∧ p.1 < p.2)).card +
        if ∃ a ∈ A, n = a + a then 1 else 0 := by
  let s := (antidiagonal n).filter (fun (p : ℕ × ℕ) ↦ p.1 ∈ A ∧ p.2 ∈ A)
  have hswap : (s.filter fun p ↦ p.2 < p.1).card = (s.filter fun p ↦ p.1 < p.2).card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [s, add_comm, and_left_comm, and_comm]
  have hoff : (s.filter fun p ↦ ¬p.1 = p.2).card = 2 * (s.filter fun p ↦ p.1 < p.2).card := by
    have hsplit : (s.filter fun p ↦ ¬p.1 = p.2) =
        (s.filter fun p ↦ p.1 < p.2) ∪ (s.filter fun p ↦ p.2 < p.1) := by
      rw [← Finset.filter_or]
      exact Finset.filter_congr fun _ _ ↦ ne_iff_lt_or_gt
    rw [hsplit, Finset.card_union_of_disjoint, hswap, two_mul]
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hdiag : (s.filter fun p ↦ p.1 = p.2).card = if ∃ a ∈ A, n = a + a then 1 else 0 := by
    split
    · next h =>
      obtain ⟨a, ha, hn⟩ := h
      refine Finset.card_eq_one.mpr ⟨(a, a), ?_⟩
      ext ⟨x, y⟩
      simp only [s, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, _⟩, heq⟩
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨hn.symm, ha, ha⟩, rfl⟩
    · next h =>
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a, b⟩ hab
      simp only [s, Finset.mem_filter, Finset.mem_antidiagonal] at hab
      obtain ⟨⟨hab, ha, _⟩, rfl⟩ := hab
      exact h ⟨a, ha, hab.symm⟩
  have h := Finset.card_filter_add_card_filter_not (s := s) (fun p ↦ p.1 = p.2)
  rw [hdiag, hoff, add_comm] at h
  rw [sumRep_def]
  simpa only [s, Finset.filter_filter] using h.symm

theorem odd_sumRep_iff (A : Set ℕ) (n : ℕ) :
    Odd (sumRep A n) ↔ ∃ a ∈ A, n = a + a := by
  rw [sumRep_eq_twice_add_diagonal, Nat.odd_iff]
  split <;> simp_all [Nat.add_mod]

end AdditiveCombinatorics
