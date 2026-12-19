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

import Mathlib

/-!
# Four-coloring monomial Cayley graphs through degree 17

This file proves a bounded-degree case of Conjecture 4.7 of Davidson,
*Coloring Monomial Cayley Graphs: The One-Parameter Case* (arXiv:2610.09474).

For nonreal integral α, the real trace α + conj α has degree at most half
the degree of α. Colorings pull back from scalar or periodic labels satisfying
the trace relation. Evaluations at 0, ±1, ±2 force the trace polynomial to
have a special shape if none of these colorings works. Eighth-, fifth- and
tenth-root norm conditions then leave only a few cases modulo two, which
are settled by explicit words of lengths 5, 7, 9 and 15.

For nonintegral generators, real weights of powers give a direct construction.
-/

namespace Arxiv.«2610.09474»

open SimpleGraph

/-- The monomial Cayley graph $\Gamma_\alpha$: the vertices are the elements of
$\mathbb{Z}[\alpha]$, and `u` and `v` are adjacent when $v - u = \pm \alpha^n$ for some `n : ℕ`. -/
def monomialCayleyGraph (α : ℂ) : SimpleGraph (Algebra.adjoin ℤ {α}) :=
  SimpleGraph.fromRel fun u v => ∃ n : ℕ, (v : ℂ) - u = α ^ n ∨ (v : ℂ) - u = -α ^ n

open Polynomial
open scoped ComplexConjugate IntermediateField

noncomputable section

private abbrev Four (a : ℂ) := (monomialCayleyGraph a).chromaticNumber ≤ 4

/-! ### The real trace and its degree -/

private def traceOf (a : ℂ) : ℂ := a + conj a

private lemma conj_trace (a : ℂ) : conj (traceOf a) = traceOf a := by
  simp [traceOf, add_comm]

private lemma norm_one_mul {a : ℂ} (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  norm_num

private lemma trace_relation {a : ℂ} (ha : ‖a‖ = 1) :
    traceOf a * a - 1 = a ^ 2 := by
  unfold traceOf
  linear_combination norm_one_mul ha

private lemma trace_integral {a : ℂ} (hi : IsIntegral ℤ a) : IsIntegral ℤ (traceOf a) :=
  hi.add (hi.map (starRingEnd ℂ).toIntAlgHom)

private lemma trace_field_real (a z : ℂ) (hz : z ∈ ℚ⟮traceOf a⟯) : conj z = z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact conj_trace _
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- The trace generates a proper subfield of ℚ(a) for nonreal a. -/
private lemma trace_degree {a : ℂ} (ha : ‖a‖ = 1) (hnr : conj a ≠ a)
    (hi : IsIntegral ℤ a) :
    2 * (minpoly ℤ (traceOf a)).natDegree ≤ (minpoly ℚ a).natDegree := by
  have hiQ : IsIntegral ℚ a := hi.tower_top
  have hb := trace_integral hi
  have hbQ : IsIntegral ℚ (traceOf a) := hb.tower_top
  have : FiniteDimensional ℚ ℚ⟮a⟯ := IntermediateField.adjoin.finiteDimensional hiQ
  have ha' := IntermediateField.mem_adjoin_simple_self ℚ a
  have hle : ℚ⟮traceOf a⟯ ≤ ℚ⟮a⟯ := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have he : conj a = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm, norm_one_mul ha])
    rw [traceOf, he]
    exact ℚ⟮a⟯.add_mem ha' (ℚ⟮a⟯.inv_mem ha')
  have hlt : Module.finrank ℚ ℚ⟮traceOf a⟯ < Module.finrank ℚ ℚ⟮a⟯ := by
    apply lt_of_not_ge
    intro h
    have he := IntermediateField.eq_of_le_of_finrank_le hle h
    exact hnr (trace_field_real a a (he.symm ▸ ha'))
  have hd := IntermediateField.finrank_dvd_of_le_right hle
  have htwo : 2 * Module.finrank ℚ ℚ⟮traceOf a⟯ ≤ Module.finrank ℚ ℚ⟮a⟯ := by
    obtain ⟨k, hk⟩ := hd
    rw [hk] at hlt ⊢
    have hk' : 2 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_left (Module.finrank ℚ ℚ⟮traceOf a⟯) (show k ≤ 1 by omega)
      omega
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hk'
  rw [IntermediateField.adjoin.finrank hiQ, IntermediateField.adjoin.finrank hbQ,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hb, (minpoly.monic hb).natDegree_map] at htwo
  exact htwo

/-! ### Pulling a coloring back to the walk on powers -/

private lemma four_of_steps {a : ℂ} (c : Algebra.adjoin ℤ {a} → Fin 4)
    (hc : ∀ (u v : Algebra.adjoin ℤ {a}) (n : ℕ), (v : ℂ) - u = a ^ n → c u ≠ c v) :
    Four a := by
  have hcol : (monomialCayleyGraph a).Colorable 4 := by
    refine ⟨Coloring.mk c ?_⟩
    intro u v h
    rw [monomialCayleyGraph, fromRel_adj] at h
    rcases h.2 with ⟨n, he | he⟩ | ⟨n, he | he⟩
    · exact hc u v n he
    · exact (hc v u n (by rw [← neg_sub, he, neg_neg])).symm
    · exact (hc v u n he).symm
    · exact hc u v n (by rw [← neg_sub, he, neg_neg])
  exact chromaticNumber_le_iff_colorable.mpr hcol

private def pairVal (a : ℂ) (P Q : ℤ[X]) : ℂ :=
  aeval (traceOf a) P + a * aeval (traceOf a) Q

private lemma pair_exists {a : ℂ} (ha : ‖a‖ = 1) (z : Algebra.adjoin ℤ {a}) :
    ∃ P Q, pairVal a P Q = z := by
  obtain ⟨z, hz⟩ := z
  change ∃ P Q, pairVal a P Q = z
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨0, 1, by simp [pairVal]⟩
  | algebraMap r => exact ⟨C r, 0, by simp [pairVal]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, rfl⟩ := hx
    obtain ⟨R, S, rfl⟩ := hy
    exact ⟨P + R, Q + S, by simp only [pairVal, map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, rfl⟩ := hx
    obtain ⟨R, S, rfl⟩ := hy
    refine ⟨P * R - Q * S, P * S + Q * R + X * Q * S, ?_⟩
    simp only [pairVal, map_add, map_sub, map_mul, aeval_X]
    linear_combination aeval (traceOf a) Q * aeval (traceOf a) S * trace_relation ha

private lemma pair_zero {a : ℂ} (hnr : conj a ≠ a) {P Q : ℤ[X]} (h : pairVal a P Q = 0) :
    aeval (traceOf a) P = 0 ∧ aeval (traceOf a) Q = 0 := by
  have hc (f : ℤ[X]) : conj (aeval (traceOf a) f) = aeval (traceOf a) f := by
    have he := aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom (traceOf a) f
    change aeval (conj (traceOf a)) f = conj (aeval (traceOf a) f) at he
    rwa [conj_trace, eq_comm] at he
  unfold pairVal at h
  have h' := congrArg (starRingEnd ℂ) h
  rw [map_add, map_mul, hc, hc, map_zero] at h'
  have hq : aeval (traceOf a) Q = 0 := by
    apply (mul_eq_zero.mp (show (conj a - a) * aeval (traceOf a) Q = 0 by
      linear_combination h' - h)).resolve_left (sub_ne_zero.mpr hnr)
  exact ⟨by simpa [hq] using h, hq⟩

/-- A trace polynomial suffices if every nonreal point on the unit circle
whose trace relations are divisible by it has a four-coloring. -/
private def Covers (F : ℤ[X]) : Prop :=
  ∀ (a : ℂ), ‖a‖ = 1 → conj a ≠ a →
    (∀ P : ℤ[X], aeval (traceOf a) P = 0 → F ∣ P) → Four a

/-- Replacing the generator by its negative does not change the allowed steps. -/
private lemma Covers.reflect {F : ℤ[X]} (h : Covers F) : Covers (F.comp (-X)) := by
  intro a ha hr hP
  have h' : Four (-a) := by
    apply h _ (by simpa using ha) (by simpa using hr)
    intro P hP'
    have hd : F.comp (-X) ∣ P.comp (-X) := by
      apply hP
      rw [aeval_comp, map_neg, aeval_X]
      simpa [traceOf, add_comm] using hP'
    obtain ⟨Q, hQ⟩ := hd
    refine ⟨Q.comp (-X), ?_⟩
    simpa [mul_comp, comp_assoc] using congrArg (fun R : ℤ[X] => R.comp (-X)) hQ
  have hle : Algebra.adjoin ℤ {a} ≤ Algebra.adjoin ℤ {-a} := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change a ∈ Algebra.adjoin ℤ {-a}
    simpa only [neg_neg] using (Algebra.adjoin ℤ {-a}).neg_mem
      (Algebra.subset_adjoin (Set.mem_singleton (-a)))
  let f : Algebra.adjoin ℤ {a} → Algebra.adjoin ℤ {-a} := fun u => ⟨u, hle u.property⟩
  obtain ⟨c⟩ := (chromaticNumber_le_iff_colorable (n := 4)).mp h'
  apply four_of_steps (fun u => c (f u))
  intro u v n he
  apply c.valid
  rw [monomialCayleyGraph, fromRel_adj]
  refine ⟨?_, Or.inl ⟨n, ?_⟩⟩
  · intro heq
    have hev : (u : ℂ) = (v : ℂ) := congrArg (fun z : Algebra.adjoin ℤ {-a} => (z : ℂ)) heq
    rw [hev, sub_self] at he
    exact pow_ne_zero n (show a ≠ 0 by rintro rfl; simp at ha) he.symm
  · change (v : ℂ) - u = (-a) ^ n ∨ (v : ℂ) - u = -(-a) ^ n
    rcases Nat.even_or_odd n with h | h
    · exact Or.inl (by rw [h.neg_pow, he])
    · exact Or.inr (by rw [h.neg_pow, neg_neg, he])

section Transfer

variable {A : Type} [AddCommGroup A]

/-- The two coefficients in the decomposition of a power satisfy the same
recurrence as the labels. The auxiliary factor r allows multiplication by X. -/
private lemma power_pair {a : ℂ} (ha : ‖a‖ = 1) (L : ℕ → ℤ[X] →+ A)
    (hL : ∀ n r, L (n + 2) r = L (n + 1) (X * r) - L n r) (n : ℕ) :
    ∃ P Q, pairVal a P Q = a ^ n ∧
      ∀ r : ℤ[X], L 0 (P * r) + L 1 (Q * r) = L n r := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, 0, by simp [pairVal], by simp⟩
  | one => exact ⟨0, 1, by simp [pairVal], by simp⟩
  | more n h0 h1 =>
    obtain ⟨P, Q, hPQ, hPQ'⟩ := h0
    obtain ⟨R, S, hRS, hRS'⟩ := h1
    refine ⟨X * R - P, X * S - Q, ?_, ?_⟩
    · have he : a ^ (n + 2) = traceOf a * a ^ (n + 1) - a ^ n := by
        rw [pow_add, pow_succ a n, ← trace_relation ha]
        ring
      rw [he, ← hPQ, ← hRS]
      simp only [pairVal, map_sub, map_mul, aeval_X]
      ring
    · intro r
      rw [hL, ← hRS', ← hPQ', sub_mul, sub_mul, mul_comm X R, mul_comm X S,
        mul_assoc R, mul_assoc S, map_sub, map_sub]
      abel

private theorem covers_of_labels {F : ℤ[X]} (L : ℕ → ℤ[X] →+ A)
    (hL : ∀ n r, L (n + 2) r = L (n + 1) (X * r) - L n r)
    (hz : ∀ n P, F ∣ P → L n P = 0)
    (c : A → Fin 4) (hc : ∀ (n : ℕ) (x : A), c x ≠ c (x + L n 1)) :
    Covers F := by
  intro a ha hnr hf
  choose P Q hpq using pair_exists ha
  let mark (u : Algebra.adjoin ℤ {a}) := L 0 (P u) + L 1 (Q u)
  apply four_of_steps (fun u => c (mark u))
  intro u v n he
  obtain ⟨R, S, hRS, hL'⟩ := power_pair ha L hL n
  have hzero : pairVal a (P v - P u - R) (Q v - Q u - S) = 0 := by
    have h : pairVal a (P v) (Q v) - pairVal a (P u) (Q u) - pairVal a R S = 0 := by
      rw [hpq, hpq, hRS, he, sub_self]
    simp only [pairVal, map_sub] at *
    exact (by linear_combination h)
  obtain ⟨h0, h1⟩ := pair_zero hnr hzero
  have h0' := hz 0 _ (hf _ h0)
  have h1' := hz 1 _ (hf _ h1)
  simp only [map_sub, sub_eq_zero] at h0' h1'
  have hstep : mark v = mark u + L n 1 := by
    rw [← hL', mul_one, mul_one, ← h0', ← h1']
    unfold mark
    abel
  rw [hstep]
  exact hc n _

/-- The trace acts on a periodic sequence as the sum of the two shifts. -/
private def shifts (I A : Type) [AddCommGroup I] [One I] [AddCommGroup A] :
    Module.End ℤ (I → A) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun w i => w (i + 1) + w (i - 1)
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp; abel }

variable {I : Type} [CommRing I]

private lemma shifts_apply (w : I → A) (i : I) :
    shifts I A w i = w (i + 1) + w (i - 1) := rfl

/-- A periodic labeling w works if the trace polynomial annihilates w and
translation by each label changes the color. -/
private theorem covers_of_cycle {F : ℤ[X]} (w : I → A)
    (hf : aeval (shifts I A) F w = 0)
    (c : A → Fin 4) (hc : ∀ i x, c x ≠ c (x + w i)) :
    Covers F := by
  let D := shifts I A
  let L : ℕ → ℤ[X] →+ A := fun n => {
    toFun := fun P => aeval D P w n
    map_zero' := by simp
    map_add' := by intro x y; simp }
  apply covers_of_labels L _ _ c
  · simpa [L] using fun (n : ℕ) => hc (n : I)
  · intro n r
    change aeval D r w ((↑(n + 2 : ℕ)) : I) =
      aeval D (X * r) w ((↑(n + 1 : ℕ)) : I) - aeval D r w (n : I)
    rw [map_mul, aeval_X, Module.End.mul_apply]
    unfold D
    rw [shifts_apply]
    push_cast
    rw [show (n : I) + 1 + 1 = n + 2 by ring, add_sub_cancel_right, add_sub_cancel_right]
  · rintro n P ⟨Q, rfl⟩
    change aeval D (F * Q) w (n : I) = 0
    rw [mul_comm, map_mul, Module.End.mul_apply]
    change aeval D Q (aeval (shifts I A) F w) (n : I) = 0
    rw [hf, map_zero]
    rfl

end Transfer

/-- For scalar trace evaluations the labels are an ordinary second-order
linear recurrence in the target ring. -/
private theorem covers_of_eval {F : ℤ[X]} {R : Type} [CommRing R] (y : R)
    (hy : aeval y F = 0) (w : ℕ → R) (hw : ∀ n, w (n + 2) = y * w (n + 1) - w n)
    (c : R → Fin 4) (hc : ∀ n x, c x ≠ c (x + w n)) : Covers F := by
  let L : ℕ → ℤ[X] →+ R := fun n => {
    toFun := fun P => aeval y P * w n
    map_zero' := by simp
    map_add' := by intro x z; simp [add_mul] }
  apply covers_of_labels L _ _ c
  · simpa [L] using hc
  · intro n r
    change aeval y r * w (n + 2) = aeval y (X * r) * w (n + 1) - aeval y r * w n
    rw [map_mul, aeval_X, hw]
    ring
  · rintro n P ⟨Q, rfl⟩
    simp [L, hy]

/-! ### Scalar evaluations of the trace -/

section Scalar

variable {R : Type} [CommRing R] {F : ℤ[X]}

private def Separates (c : R → Fin 4) (s : R) : Prop := ∀ x, c x ≠ c (x + s)

private lemma Separates.neg {c : R → Fin 4} {s : R} (h : Separates c s) :
    Separates c (-s) := by
  intro x
  simpa using (h (x + -s)).symm

private lemma covers_of_either (y : R) (hy : aeval y F = 0 ∨ aeval (-y) F = 0)
    (w : ℕ → R) (hw : ∀ n, w (n + 2) = y * w (n + 1) - w n)
    (c : R → Fin 4) (hc : ∀ n, Separates c (w n)) : Covers F := by
  rcases hy with hy | hy
  · exact covers_of_eval y hy w hw c hc
  · apply covers_of_eval (-y) hy (fun n => (-1) ^ n * w n) _ c
    · intro n
      change Separates c ((-1) ^ n * w n)
      rcases Nat.even_or_odd n with he | ho
      · simpa [he.neg_one_pow] using hc n
      · simpa [ho.neg_one_pow] using (hc n).neg
    · intro n
      rw [hw, pow_succ, pow_succ]
      ring

/-- An invariant on two consecutive step labels gives a coloring. -/
private lemma covers_of_invariant (y : R) (hy : aeval y F = 0 ∨ aeval (-y) F = 0)
    (c : R → Fin 4) (P : R → R → Prop) (u v : R) (hs : P u v)
    (hstep : ∀ x z, P x z → P z (y * z - x))
    (hsep : ∀ x z, P x z → Separates c x) : Covers F := by
  let r : ℕ → R × R := Nat.rec (u, v) fun _ t => (t.2, y * t.2 - t.1)
  have hr (n : ℕ) : P (r n).1 (r n).2 := by
    induction n with
    | zero => exact hs
    | succ n ih => exact hstep _ _ ih
  exact covers_of_either y hy (fun n => (r n).1) (fun _ => rfl) c (fun n => hsep _ _ (hr n))

private lemma covers_two (hy : aeval (2 : R) F = 0 ∨ aeval (-2 : R) F = 0)
    (c : R → Fin 4) (s : R) (hs : Separates c s) : Covers F :=
  covers_of_either (2 : R) hy (fun _ => s) (fun _ => by ring) c (fun _ => hs)

private lemma covers_zero (hy : aeval (0 : R) F = 0)
    (c : R → Fin 4) (s : R) (hs : Separates c s) : Covers F := by
  refine covers_of_invariant 0 (Or.inl hy) c (fun x z => Separates c x ∧ Separates c z)
    s s ⟨hs, hs⟩ ?_ (fun _ _ h => h.1)
  exact fun _ _ h => ⟨h.2, by simpa using h.1.neg⟩

/-- For trace one the period is six, with three labels up to sign. -/
private lemma covers_one (hy : aeval (1 : R) F = 0 ∨ aeval (-1 : R) F = 0)
    (c : R → Fin 4) (s t : R)
    (hs : Separates c s) (ht : Separates c t) (hst : Separates c (t - s)) : Covers F := by
  refine covers_of_invariant 1 hy c
    (fun x z => Separates c x ∧ Separates c z ∧ Separates c (z - x))
    s t ⟨hs, ht, hst⟩ ?_ (fun _ _ h => h.1)
  intro x z h
  rw [one_mul, sub_right_comm, sub_self, zero_sub]
  exact ⟨h.2.1, h.2.2, h.1.neg⟩

/-- For trace y with y² = 2 the period is eight. Taking equal initial
labels s gives the successive labels s, s, t, -t, -s, -s, -t, t. -/
private lemma covers_sqrt_two (y : R) (hy : aeval y F = 0) (h2 : y ^ 2 = 2)
    (c : R → Fin 4) (s : R) (hs : Separates c s)
    (ht : Separates c ((y - 1) * s)) : Covers F := by
  let t := (y - 1) * s
  have hys : y * s = s + t := by unfold t; ring
  have hyt : y * t = s - t := by
    unfold t
    linear_combination s * h2
  let P := fun x z : R => (x = s ∧ z = s) ∨ (x = s ∧ z = t) ∨
    (x = t ∧ z = -t) ∨ (x = -t ∧ z = -s)
  have hstep (x z : R) (h : P x z) : P z (y * z - x) ∨ P (-z) (-(y * z - x)) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, by rw [hys]; abel⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hyt]; abel⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [mul_neg, hyt]; abel⟩)))
    · exact Or.inr (Or.inl ⟨neg_neg _, by rw [mul_neg, hys]; abel⟩)
  have hsep (x z : R) (h : P x z) : Separates c x := by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hs
    · exact hs
    · exact ht
    · exact ht.neg
  refine covers_of_invariant y (Or.inl hy) c (fun x z => P x z ∨ P (-x) (-z))
    s s (Or.inl (Or.inl ⟨rfl, rfl⟩)) ?_ ?_
  · rintro x z (h | h)
    · exact hstep _ _ h
    · simpa only [mul_neg, neg_sub_neg, neg_sub, neg_neg, or_comm] using (hstep _ _ h).symm
  · rintro x z (h | h)
    · exact hsep _ _ h
    · simpa using (hsep _ _ h).neg

end Scalar

/-! ### Four consecutive arcs in a finite cyclic group -/

private def quarter {p : ℕ} (x : ZMod p) : Fin 4 :=
  if 4 * x.val < p then 0 else if 4 * x.val < 2 * p then 1
  else if 4 * x.val < 3 * p then 2 else 3

private def Middle {p : ℕ} (x : ZMod p) : Prop :=
  p ≤ 4 * x.val ∧ 4 * x.val ≤ 3 * p

private lemma quarter_short {p : ℕ} [NeZero p] {x y : ZMod p} (h : quarter x = quarter y) :
    4 * y.val < 4 * x.val + p := by
  have hy := y.val_lt
  unfold quarter at h
  split_ifs at h <;> first | contradiction | omega

private lemma Middle.separates {p : ℕ} [NeZero p] {s : ZMod p} (hs : Middle s) :
    Separates quarter s := by
  intro x he
  have h1 := quarter_short he
  have h2 := quarter_short he.symm
  unfold Middle at hs
  rcases lt_or_ge (x.val + s.val) p with h | h
  · rw [ZMod.val_add_of_lt h] at h1
    omega
  · have := ZMod.val_add_val_of_le h
    omega

private lemma half_middle (p : ℕ) (hp : 2 ≤ p) : Middle ((p / 2 : ℕ) : ZMod p) := by
  unfold Middle
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

private lemma triangle_middle (p : ℕ) (hp : 3 ≤ p) (h5 : p ≠ 5) :
    ∃ s : ZMod p, Middle s ∧ Middle (s + s) := by
  let k := (p + 3) / 4
  have h : k + k < p := by unfold k; omega
  refine ⟨k, ?_, ?_⟩
  · unfold Middle
    rw [ZMod.val_natCast_of_lt (by omega)]
    unfold k
    omega
  · unfold Middle
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt h]
    unfold k
    omega

private lemma aeval_mod {F : ℤ[X]} {a : ℤ} {p : ℕ} (h : p ∣ (F.eval a).natAbs) :
    aeval (a : ZMod p) F = 0 := by
  have he := aeval_algebraMap_apply (ZMod p) a F
  rw [coe_aeval_eq_eval] at he
  change aeval (a : ZMod p) F = ((F.eval a : ℤ) : ZMod p) at he
  rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  exact h

section Simultaneous

open Finset

private lemma val_add_cases {p : ℕ} [NeZero p] (x y : ZMod p) :
    (x + y).val = x.val + y.val ∨ x.val + y.val = (x + y).val + p := by
  rcases lt_or_ge (x.val + y.val) p with h | h
  · exact Or.inl (ZMod.val_add_of_lt h)
  · exact Or.inr (ZMod.val_add_val_of_le h)

/-- If the middle half and its dilation are disjoint, multiplication by t must
swap the two halves of the nonzero residues. In particular t, 2t, 3t would
all be in the middle half when p ≥ 13. -/
private lemma simultaneous_middle {p : ℕ} [Fact p.Prime] (hp5 : p ≠ 5)
    (t : ZMod p) (ht : t ≠ 0) : ∃ s, Middle s ∧ Middle (t * s) := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  let J := Icc ((p + 3) / 4) (3 * p / 4)
  let S := J.image (fun k : ℕ => (k : ZMod p))
  have hJ (k : ℕ) (hk : k ∈ J) : k < p := by
    have := (mem_Icc.mp hk).2
    omega
  have hS (x : ZMod p) : x ∈ S ↔ Middle x := by
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      unfold Middle
      rw [ZMod.val_natCast_of_lt (hJ _ hk)]
      have := mem_Icc.mp hk
      omega
    · intro hx
      exact mem_image.mpr ⟨x.val, mem_Icc.mpr (by unfold Middle at hx; omega),
        ZMod.natCast_zmod_val x⟩
  have hcard : S.card = 3 * p / 4 + 1 - (p + 3) / 4 := by
    have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p)) J := by
      intro a ha b hb he
      have hv := congrArg ZMod.val he
      rwa [ZMod.val_natCast_of_lt (hJ _ ha), ZMod.val_natCast_of_lt (hJ _ hb)] at hv
    rw [show S.card = J.card from card_image_iff.mpr hinj, Nat.card_Icc]
  have h0 : (0 : ZMod p) ∉ S := by
    rw [hS, Middle, ZMod.val_zero]
    omega
  let T := (insert (0 : ZMod p) S)ᶜ
  have hT : T.card = p - (S.card + 1) := by
    unfold T
    rw [card_compl, ZMod.card, card_insert_of_notMem h0]
  by_contra! hdis
  have hmap : Set.MapsTo (t * ·) (S : Set (ZMod p)) T := by
    intro x hx
    apply mem_compl.mpr
    rw [mem_insert, hS]
    exact not_or.mpr ⟨mul_ne_zero ht (by rintro rfl; exact h0 hx), hdis x ((hS x).mp hx)⟩
  have hinj : Set.InjOn (t * ·) (S : Set (ZMod p)) := fun _ _ _ _ he => mul_left_cancel₀ ht he
  have hle := card_le_card_of_injOn _ hmap hinj
  have hp9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
  have hodd : p = 2 ∨ p % 2 = 1 := hp.eq_two_or_odd
  have hlarge : 13 ≤ p := by omega
  have hsur := surjOn_of_injOn_of_card_le _ hmap hinj (by omega)
  have hsmall (k : ℕ) (h1 : 1 ≤ k) (h3 : k ≤ 3) : Middle (t * (k : ZMod p)) := by
    have hval : (k : ZMod p).val = k := ZMod.val_natCast_of_lt (by omega)
    have hzero : (k : ZMod p) ≠ 0 := fun he => by rw [he, ZMod.val_zero] at hval; omega
    by_contra hh
    have hmem : t * k ∈ T := mem_compl.mpr (by
      rw [mem_insert, hS]; exact not_or.mpr ⟨mul_ne_zero ht hzero, hh⟩)
    obtain ⟨x, hx, he⟩ := hsur hmem
    have hxe : x = k := mul_left_cancel₀ ht he
    have hmx := (hS x).mp hx
    rw [hxe, Middle, hval] at hmx
    omega
  have hv1 : Middle t := by simpa using hsmall 1 le_rfl (by decide)
  have hv2 : Middle (t + t) := by simpa [mul_two] using hsmall 2 (by decide) (by decide)
  have hv3 : Middle (t + t + t) := by
    rw [show t + t + t = t * (↑(3 : ℕ) : ZMod p) by push_cast; ring]
    exact hsmall 3 (by decide) le_rfl
  have ha := val_add_cases t t
  have hb := val_add_cases (t + t) t
  unfold Middle at hv1 hv2 hv3
  omega

end Simultaneous

/-! ### Evaluations at the five small integers -/

private def torusTwo (z : ZMod 2 × ZMod 2) : Fin 4 :=
  ![![0, 1], ![2, 3]] z.1 z.2

private def torusFive (z : ZMod 5 × ZMod 5) : Fin 4 :=
  ![![0, 1, 0, 1, 2], ![2, 3, 2, 0, 1], ![0, 1, 3, 2, 3],
    ![2, 0, 1, 0, 1], ![1, 2, 3, 2, 0]] z.1 z.2

private lemma pair_eval {p : ℕ} {F : ℤ[X]} {y : ZMod p} (hy : aeval y F = 0) :
    aeval (y, y) F = 0 := by
  rw [aeval_prod]
  simp [hy]

private lemma covers_triangle {F : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hy : aeval (1 : ZMod p) F = 0 ∨ aeval (-1 : ZMod p) F = 0) : Covers F := by
  have hy' : aeval (1 : ZMod p × ZMod p) F = 0 ∨ aeval (-1 : ZMod p × ZMod p) F = 0 :=
    hy.imp (fun h => pair_eval h) (fun h => pair_eval h)
  by_cases hp2 : p = 2
  · subst p
    refine covers_one hy' torusTwo (1, 0) (0, 1) ?_ ?_ ?_ <;> unfold Separates <;> decide
  by_cases hp5 : p = 5
  · subst p
    refine covers_one hy' torusFive (1, 0) (0, 1) ?_ ?_ ?_ <;> unfold Separates <;> decide
  have := hp.two_le
  obtain ⟨s, hs, hd⟩ := triangle_middle p (by omega) hp5
  have : NeZero p := ⟨hp.ne_zero⟩
  refine covers_one hy quarter s (-s) hs.separates hs.separates.neg ?_
  rw [show -s - s = -(s + s) by abel]
  exact hd.separates.neg

private lemma small_values {F : ℤ[X]} (hf : ¬ Covers F)
    (k : ℤ) (hk : -2 ≤ k ∧ k ≤ 2) : F.eval k = 1 ∨ F.eval k = -1 := by
  by_contra! hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (show (F.eval k).natAbs ≠ 1 by omega)
  have he := aeval_mod hd
  have : NeZero p := ⟨hp.ne_zero⟩
  have hs := (half_middle p hp.two_le).separates
  apply hf
  obtain ⟨hl, hr⟩ := hk
  interval_cases k
  · norm_num only [Int.cast_neg, Int.cast_ofNat] at he
    exact covers_two (Or.inr he) _ _ hs
  · norm_num only [Int.cast_neg, Int.cast_one] at he
    exact covers_triangle hp (Or.inr he)
  · rw [Int.cast_zero] at he
    exact covers_zero he _ _ hs
  · rw [Int.cast_one] at he
    exact covers_triangle hp (Or.inl he)
  · norm_num only [Int.cast_ofNat] at he
    exact covers_two (Or.inl he) _ _ hs

/-! ### Rigidity at the five small traces -/

private def five : ℤ[X] := X * (X ^ 2 - 1) * (X ^ 2 - 4)

private lemma five_factored :
    five = (X - C (2 : ℤ)) * (X - C (-2)) * (X - C 1) * (X - C (-1)) * (X - C 0) := by
  norm_num [five]
  ring

private lemma five_monic : five.Monic := by
  rw [five_factored]
  repeat first | apply Monic.mul | apply monic_X_sub_C

private lemma five_degree : five.natDegree = 5 := by
  unfold five
  compute_degree!

/-- Divisibility by X - 2 first forces equal values at -2 and 2.
The remaining three divisions force the same sign at 1, -1 and 0. -/
private lemma five_factor {F : ℤ[X]} (hf : ¬ Covers F) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ five ∣ F - C s := by
  let s := F.eval 2
  have hs : s = 1 ∨ s = -1 := small_values hf 2 (by decide)
  refine ⟨s, hs, ?_⟩
  have h0 : (X - C (2 : ℤ)) ∣ F - C s :=
    dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot, s])
  obtain ⟨P, hP⟩ := h0
  have h1 : (X - C (-2 : ℤ)) ∣ P := by
    apply dvd_iff_isRoot.mpr
    change P.eval (-2) = 0
    have he := congrArg (eval (-2)) hP
    norm_num at he
    have := small_values hf (-2) (by decide)
    omega
  obtain ⟨Q, hQ⟩ := h1
  have h2 : (X - C (1 : ℤ)) ∣ Q := by
    apply dvd_iff_isRoot.mpr
    change Q.eval 1 = 0
    have he := congrArg (eval 1) hP
    rw [hQ] at he
    norm_num at he
    have := small_values hf 1 (by decide)
    omega
  obtain ⟨R, hR⟩ := h2
  have h3 : (X - C (-1 : ℤ)) ∣ R := by
    apply dvd_iff_isRoot.mpr
    change R.eval (-1) = 0
    have he := congrArg (eval (-1)) hP
    rw [hQ, hR] at he
    norm_num at he
    have := small_values hf (-1) (by decide)
    omega
  obtain ⟨T, hT⟩ := h3
  have h4 : (X - C (0 : ℤ)) ∣ T := by
    apply dvd_iff_isRoot.mpr
    change T.eval 0 = 0
    have he := congrArg (eval 0) hP
    rw [hQ, hR, hT] at he
    norm_num only [eval_sub, eval_mul, eval_X, eval_C] at he
    have := small_values hf 0 (by decide)
    omega
  obtain ⟨U, hU⟩ := h4
  refine ⟨U, ?_⟩
  rw [five_factored, hP, hQ, hR, hT, hU]
  ring

private lemma five_quotient {F : ℤ[X]} (hf : ¬ Covers F) (hm : F.Monic)
    (hd : 0 < F.natDegree) :
    ∃ (s : ℤ) (Q : ℤ[X]), (s = 1 ∨ s = -1) ∧ Q.Monic ∧
      F.natDegree = 5 + Q.natDegree ∧ F = C s + five * Q := by
  obtain ⟨s, hs, Q, he⟩ := five_factor hf
  have hms : (F - C s).Monic :=
    hm.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))
  rw [he] at hms
  have hQ := five_monic.of_mul_monic_left hms
  refine ⟨s, Q, hs, hQ, ?_, by rw [← he]; ring⟩
  have h := congrArg natDegree he
  rwa [natDegree_sub_C, natDegree_mul five_monic.ne_zero hQ.ne_zero, five_degree] at h

/-- If both remainder coefficients vanish in the target, one can use any
periodic word annihilated by the divisor G. -/
private lemma common_factor {I R : Type} [CommRing I] [CommRing R]
    {F G H : ℤ[X]} {a b : ℤ} (hf : F = C a + C b * X + H * G)
    (ha : (a : R) = 0) (hb : (b : R) = 0) (w : I → R)
    (hw : aeval (shifts I R) G w = 0) (c : R → Fin 4)
    (hc : ∀ i, Separates c (w i)) : Covers F := by
  let D := shifts I R
  have hcast (k : ℤ) (hk : (k : R) = 0) (v : I → R) :
      (aeval D (C k)) v = 0 := by
    rw [aeval_C]
    change (↑k : Module.End ℤ (I → R)) v = 0
    rw [Module.End.intCast_apply]
    funext i
    simp [Pi.smul_apply, zsmul_eq_mul, hk]
  apply covers_of_cycle w _ c hc
  change aeval D F w = 0
  rw [hf, map_add, map_add, map_mul, map_mul, LinearMap.add_apply, LinearMap.add_apply,
    Module.End.mul_apply, Module.End.mul_apply, hcast _ ha, hcast _ hb]
  change aeval D G w = 0 at hw
  rw [hw, map_zero, add_zero, add_zero]

/-! ### The eighth roots. Evaluating the trace subject to Y² = 2 -/

private lemma four_shift {A : Type} [AddCommGroup A] (w : ZMod 8 → A)
    (hw : ∀ i, w (i + 4) = -w i) :
    aeval (shifts (ZMod 8) A) (X ^ 2 - 2 : ℤ[X]) w = 0 := by
  rw [map_sub, map_pow, aeval_X, map_ofNat, pow_two, LinearMap.sub_apply, Module.End.mul_apply,
    show (2 : Module.End ℤ (ZMod 8 → A)) = 1 + 1 by norm_num,
    LinearMap.add_apply, Module.End.one_apply]
  funext i
  have h := hw (i - 1 - 1)
  rw [show i - 1 - 1 + 4 = i + 1 + 1 by ring] at h
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, shifts_apply, add_sub_cancel_right,
    sub_add_cancel, h]
  abel

private lemma eight_common {F H : ℤ[X]} {a b : ℤ} {p : ℕ} (hp : p.Prime)
    (hf : F = C a + C b * X + H * (X ^ 2 - 2))
    (ha : (a : ZMod p) = 0) (hb : (b : ZMod p) = 0) : Covers F := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let s : ZMod p := (↑(p / 2 : ℕ))
  let w : ZMod 8 → ZMod p := fun i => if i.val < 4 then s else -s
  have hs : Separates quarter s := (half_middle p hp.two_le).separates
  have hw (i : ZMod 8) : w (i + 4) = -w i := by
    have he := val_add_cases i 4
    rw [show (4 : ZMod 8).val = 4 by decide] at he
    have hi := i.val_lt
    have hi' := (i + 4).val_lt
    unfold w
    split_ifs <;> first | rfl | exact (neg_neg _).symm | omega
  apply common_factor hf ha hb w (four_shift w hw) quarter
  intro i
  unfold w
  split
  · exact hs
  · exact hs.neg

private lemma no_sqrt_two_five : ∀ z : ZMod 5, z ^ 2 ≠ 2 := by decide

private lemma eight_norm {F H : ℤ[X]} {a b : ℤ}
    (hf : F = C a + C b * X + H * (X ^ 2 - 2)) (hn : ¬ Covers F) :
    a ^ 2 - 2 * b ^ 2 = 1 ∨ a ^ 2 - 2 * b ^ 2 = -1 := by
  by_contra! h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (show (a ^ 2 - 2 * b ^ 2).natAbs ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  have he : (a : ZMod p) ^ 2 - 2 * (b : ZMod p) ^ 2 = 0 := by
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd)
    push_cast at hc
    exact hc
  apply hn
  by_cases hb : (b : ZMod p) = 0
  · have ha : (a : ZMod p) = 0 := by simpa [hb] using he
    exact eight_common hp hf ha hb
  let y := -(a : ZMod p) / b
  have hy : y ^ 2 = 2 := by
    unfold y
    rw [div_pow, neg_sq, div_eq_iff (pow_ne_zero 2 hb)]
    exact sub_eq_zero.mp he
  have hval : aeval y F = 0 := by
    rw [hf, map_add, map_add, map_mul, map_mul, map_sub, map_pow, aeval_X,
      map_ofNat, aeval_C, aeval_C, hy, sub_self, mul_zero, add_zero]
    change (a : ZMod p) + b * y = 0
    rw [show (b : ZMod p) * y = -a by unfold y; field_simp, add_neg_cancel]
  have hne : y - 1 ≠ 0 := by
    intro hy1
    rw [sub_eq_zero.mp hy1, one_pow] at hy
    exact one_ne_zero (by linear_combination -hy)
  have hp5 : p ≠ 5 := by
    intro heq
    subst p
    exact no_sqrt_two_five y hy
  obtain ⟨s, hs, ht⟩ := simultaneous_middle hp5 (y - 1) hne
  exact covers_sqrt_two y hval hy quarter s hs.separates ht.separates

/-! ### The eighth-root norm fixes the parity of the last two coefficients -/

private def cubic (d a b c : ℤ) : ℤ[X] :=
  C d * X ^ 3 + C a * X ^ 2 + C b * X + C c

private def form (s d a b c : ℤ) : ℤ[X] := C s + five * cubic d a b c

private lemma cubic_coeffs {Q : ℤ[X]} (hq : Q.natDegree ≤ 3) :
    Q = cubic (Q.coeff 3) (Q.coeff 2) (Q.coeff 1) (Q.coeff 0) := by
  calc
    _ = ∑ k ∈ Finset.range 4, C (Q.coeff k) * X ^ k :=
      Q.as_sum_range_C_mul_X_pow' (by omega)
    _ = _ := by simp [Finset.sum_range_succ, cubic]; ring

private lemma form_remainder (s d a b c : ℤ) :
    ∃ H, form s d a b c =
      C (s - 4 * (2 * d + b)) + C (-2 * (2 * a + c)) * X + H * (X ^ 2 - 2) := by
  use X * (X ^ 2 - 3) * cubic d a b c - 2 * (C d * (X ^ 2 + 2) + C a * X + C b)
  simp only [form, five, cubic, map_sub, map_add, map_mul, map_neg, map_ofNat]
  ring

private lemma norm_parity {s u v : ℤ} (hs : s = 1 ∨ s = -1)
    (he : (s - 4 * u) ^ 2 - 2 * (-2 * v) ^ 2 = 1 ∨
      (s - 4 * u) ^ 2 - 2 * (-2 * v) ^ 2 = -1) : u % 2 = v % 2 := by
  have hv : v ^ 2 % 2 = v % 2 := by
    rw [pow_two, Int.mul_emod]
    have h : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases h with h | h <;> rw [h] <;> decide
  rcases hs with rfl | rfl <;> rcases he with he | he <;> ring_nf at he <;> omega

private lemma form_parity {s d a b c : ℤ} (hs : s = 1 ∨ s = -1)
    (hn : ¬ Covers (form s d a b c)) : b % 2 = c % 2 := by
  obtain ⟨H, he⟩ := form_remainder s d a b c
  have := norm_parity hs (eight_norm he hn)
  omega

/-! ### Binary cyclic labels -/

private abbrev Bits := ZMod 2 × ZMod 2

private lemma bits_sep {s : Bits} (hs : s ≠ 0) :
    Separates (Fintype.equivFinOfCardEq (show Fintype.card Bits = 4 by decide)) s := by
  intro x he
  have h := (Fintype.equivFinOfCardEq (show Fintype.card Bits = 4 by decide)).injective he
  exact hs (by simpa using h.symm)

private lemma bits_cast {I : Type} {a b : ℤ} (he : a % 2 = b % 2) :
    (a : Module.End ℤ (I → Bits)) = b := by
  have h2 : (a : ZMod 2) = b := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    omega
  have h : (a : Bits) = (b : Bits) := Prod.ext h2 h2
  apply LinearMap.ext
  intro w
  funext i
  rw [Module.End.intCast_apply, Module.End.intCast_apply, Pi.smul_apply, Pi.smul_apply,
    zsmul_eq_mul, zsmul_eq_mul, h]

private lemma form_mod_two {s d a b c d' a' b' c' : ℤ}
    (hs : s = 1 ∨ s = -1) (hd : d % 2 = d' % 2) (ha : a % 2 = a' % 2)
    (hb : b % 2 = b' % 2) (hc : c % 2 = c' % 2)
    {I : Type} (D : Module.End ℤ (I → Bits)) :
    aeval D (form s d a b c) = aeval D (form 1 d' a' b' c') := by
  have hl {u v : ℤ} (h : u % 2 = v % 2) : aeval D (C u) = aeval D (C v) := by
    rw [aeval_C, aeval_C]
    exact bits_cast h
  simp only [form, cubic, map_add, map_mul, hl (show s % 2 = 1 % 2 by omega),
    hl hd, hl ha, hl hb, hl hc]

private def w5 : ZMod 5 → Bits := ![(1,0), (0,1), (1,1), (1,0), (1,0)]
private def w9 : ZMod 9 → Bits :=
  ![(1,0), (1,0), (1,0), (0,1), (0,1), (0,1), (1,1), (1,1), (1,1)]

private lemma binary_covers {I : Type} [CommRing I] (w : I → Bits) (hw : ∀ i, w i ≠ 0)
    {F : ℤ[X]} (hf : aeval (shifts I Bits) F w = 0) : Covers F :=
  covers_of_cycle w hf _ (fun i => bits_sep (hw i))

private lemma five_labels :
    aeval (shifts (ZMod 5) Bits) (form 1 0 1 0 0) w5 = 0 := by
  simp only [form, cubic, five, map_add, map_mul, map_sub, map_pow,
    map_zero, map_one, map_ofNat, aeval_X, zero_mul, one_mul, zero_add, add_zero]
  funext i
  fin_cases i <;> decide +kernel

private lemma five_labels_linear :
    aeval (shifts (ZMod 5) Bits) (form 1 0 0 1 1) w5 = 0 := by
  simp only [form, cubic, five, map_add, map_mul, map_sub, map_pow,
    map_zero, map_one, map_ofNat, aeval_X, zero_mul, one_mul, zero_add, add_zero]
  funext i
  fin_cases i <;> decide +kernel

private lemma nine_labels :
    aeval (shifts (ZMod 9) Bits) (form 1 0 1 1 1) w9 = 0 := by
  simp only [form, cubic, five, map_add, map_mul, map_sub, map_pow,
    map_zero, map_one, map_ofNat, aeval_X, zero_mul, one_mul, zero_add]
  funext i
  fin_cases i <;> decide +kernel

/-- The constant quotient is ruled out by parity. The remaining monic quotients
of degree at most two reduce to Y+1, Y² or Y²+Y+1 modulo two. -/
private lemma quadratic_case {s a b c : ℤ} (hs : s = 1 ∨ s = -1)
    (hm : a = 1 ∨ (a = 0 ∧ (b = 1 ∨ (b = 0 ∧ c = 1)))) :
    Covers (form s 0 a b c) := by
  by_contra hn
  have he := form_parity hs hn
  apply hn
  rcases hm with rfl | ⟨rfl, h⟩
  · by_cases hb : b % 2 = 0
    · apply binary_covers w5 (by decide)
      rw [form_mod_two (d' := 0) (a' := 1) (b' := 0) (c' := 0) hs rfl rfl (by omega)
        (by omega)]
      exact five_labels
    · apply binary_covers w9 (by decide)
      rw [form_mod_two (d' := 0) (a' := 1) (b' := 1) (c' := 1) hs rfl rfl (by omega)
        (by omega)]
      exact nine_labels
  · have hb : b = 1 := by omega
    apply binary_covers w5 (by decide)
    rw [form_mod_two (d' := 0) (a' := 0) (b' := 1) (c' := 1) hs rfl rfl (by omega)
      (by omega)]
    exact five_labels_linear

private lemma small_quotient {s : ℤ} (hs : s = 1 ∨ s = -1)
    {Q : ℤ[X]} (hm : Q.Monic) (hd : Q.natDegree ≤ 2) :
    Covers (C s + five * Q) := by
  have he := cubic_coeffs (show Q.natDegree ≤ 3 by omega)
  rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 3 by omega)] at he
  rw [he]
  apply quadratic_case hs
  have h := hm.coeff_natDegree
  rcases lt_or_eq_of_le hd with h2 | h2
  · refine Or.inr ⟨coeff_eq_zero_of_natDegree_lt h2, ?_⟩
    rcases lt_or_eq_of_le (show Q.natDegree ≤ 1 by omega) with h1 | h1
    · exact Or.inr ⟨coeff_eq_zero_of_natDegree_lt h1, by rwa [show Q.natDegree = 0 by omega] at h⟩
    · exact Or.inl (by rwa [h1] at h)
  · exact Or.inl (by rwa [h2] at h)

/-! ### A short lattice vector for traces of primitive fifth roots -/

/-- Two of the first thirteen multiples land in the same twelfth of the circle.
Their difference gives a nonzero short vector in the congruence lattice. -/
private lemma short_vector {p : ℕ} (hp : 144 ≤ p) (y : ZMod p) :
    ∃ u v : ℤ, u ≠ 0 ∧ y * u = v ∧ 12 * |u| ≤ (p : ℤ) ∧ 12 * |v| ≤ (p : ℤ) := by
  have hp' : 0 < p := by omega
  have : NeZero p := ⟨hp'.ne'⟩
  let f (i : Fin 13) := (y * i.val).val
  let bin (i : Fin 13) : Fin 12 :=
    ⟨12 * f i / p, (Nat.div_lt_iff_lt_mul hp').mpr (Nat.mul_lt_mul_of_pos_left
      (ZMod.val_lt _) (by decide))⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  have he' : 12 * f i / p = 12 * f j / p := congrArg Fin.val he
  refine ⟨(i.val : ℤ) - j.val, (f i : ℤ) - f j, ?_, ?_, ?_, ?_⟩
  · exact sub_ne_zero.mpr (by exact_mod_cast (mt Fin.ext hij))
  · unfold f
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_sub]
  · have hi := i.isLt
    have hj := j.isLt
    rw [mul_comm, ← abs_of_nonneg (show (0 : ℤ) ≤ 12 by decide), ← abs_mul, abs_le]
    omega
  · have hi := Nat.lt_mul_div_succ (12 * f i) hp'
    have hj := Nat.lt_mul_div_succ (12 * f j) hp'
    have hi' := Nat.mul_div_le (12 * f i) p
    have hj' := Nat.mul_div_le (12 * f j) p
    rw [he'] at hi hi'
    rw [Nat.mul_add, Nat.mul_one] at hi hj
    rw [mul_comm, ← abs_of_nonneg (show (0 : ℤ) ≤ 12 by decide), ← abs_mul, abs_le]
    omega

/-- The vectors (u,v) and (v,u-v) are independent for u ≠ 0. -/
private lemma golden_det {u : ℤ} (hu : u ≠ 0) (v : ℤ) :
    (u : ℝ) * (u - v) - (v : ℝ) ^ 2 ≠ 0 := by
  intro h
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  have hq : (((u : ℝ) + 2 * v) / u) ^ 2 = 5 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hu')]
    linear_combination -4 * h
  have hi : Irrational (Real.sqrt 5) := by
    simpa using (Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide))
  apply hi.ne_rat |((u : ℚ) + 2 * v) / u|
  rw [← hq, Real.sqrt_sq_eq_abs]
  push_cast
  rfl

private lemma round_error {p x : ℝ} (hx : 12 * |x| ≤ p) (a : ℝ) :
    |((⌊a + 1 / 2⌋ : ℤ) - a) * x| ≤ p / 24 := by
  have h : |(⌊a + 1 / 2⌋ : ℤ) - a| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (a + 1 / 2), Int.lt_floor_add_one (a + 1 / 2)]
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (by linarith)

/-- Round the coefficients of (p/4, 3p/8) in the two short lattice vectors.
In the sum of the two coordinates one pair of errors cancels. -/
private lemma rounded_vector {p u v : ℝ} (hu : 12 * |u| ≤ p) (hv : 12 * |v| ≤ p)
    (hd : u * (u - v) - v ^ 2 ≠ 0) :
    ∃ m n : ℤ, let z := (m : ℝ) * u + n * v
                 let r := (m : ℝ) * v + n * (u - v)
                 p ≤ 8 * z ∧ 8 * z ≤ 3 * p ∧ p ≤ 4 * r ∧ 4 * (z + r) ≤ 3 * p := by
  let a := (p / 4 * (u - v) - 3 * p / 8 * v) / (u * (u - v) - v ^ 2)
  let b := (3 * p / 8 * u - p / 4 * v) / (u * (u - v) - v ^ 2)
  have ha : a * u + b * v = p / 4 := by unfold a b; field_simp; ring
  have hb : a * v + b * (u - v) = 3 * p / 8 := by unfold a b; field_simp; ring
  have h1 := abs_le.mp (round_error hu a)
  have h2 := abs_le.mp (round_error hv a)
  have h3 := abs_le.mp (round_error hu b)
  have h4 := abs_le.mp (round_error hv b)
  have hp : 0 ≤ p := le_trans (by positivity) hu
  refine ⟨⌊a + 1 / 2⌋, ⌊b + 1 / 2⌋, ?_⟩
  dsimp only
  constructor
  · linarith only [h1.1, h4.1, ha, hp]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h1.2, h4.2, ha, hp]
  · linarith only [h2.1, h3.1, h4.2, hb]
  · linarith only [h1.2, h2.2, h3.2, ha, hb]

set_option maxHeartbeats 1500000 in
private theorem small_check :
    ∀ p : Fin 145, 2 ≤ p.val → ∀ y : Fin p.val, (y.val * y.val + y.val) % p.val = 1 →
      ∃ z : Fin p.val, p.val ≤ 8 * z.val ∧ 8 * z.val ≤ 3 * p.val ∧
        p.val ≤ 4 * ((y.val * z.val) % p.val) ∧
        4 * (z.val + (y.val * z.val) % p.val) ≤ 3 * p.val := by
  decide +kernel

/-- When y² + y = 1 the congruence y u = v is preserved by (u,v) ↦ (v,u-v).
Consequently the rounded point still lies in the congruence lattice. -/
private lemma golden_point {p : ℕ} (hp : 2 ≤ p) (y : ZMod p) (hy : y ^ 2 + y = 1) :
    ∃ z : ZMod p, p ≤ 8 * z.val ∧ 8 * z.val ≤ 3 * p ∧ p ≤ 4 * (y * z).val ∧
      4 * (z.val + (y * z).val) ≤ 3 * p := by
  have : NeZero p := ⟨by omega⟩
  by_cases h : 144 ≤ p
  · obtain ⟨u, v, hu, he, hu', hv'⟩ := short_vector h y
    obtain ⟨m, n, hmn⟩ := rounded_vector (p := (p : ℝ)) (by exact_mod_cast hu')
      (by exact_mod_cast hv') (golden_det hu v)
    let z := m * u + n * v
    let r := m * v + n * (u - v)
    have hz : (p : ℤ) ≤ 8 * z ∧ 8 * z ≤ 3 * p ∧ (p : ℤ) ≤ 4 * r ∧
        4 * (z + r) ≤ 3 * p := by
      unfold z r
      dsimp only at hmn
      exact_mod_cast hmn
    have hr : y * (v : ZMod p) = u - (v : ZMod p) := by
      rw [← he]
      linear_combination (u : ZMod p) * hy
    have heq : y * (z : ZMod p) = (r : ZMod p) := by
      unfold z r
      push_cast
      rw [mul_add, mul_left_comm y, mul_left_comm y (n : ZMod p), he, hr]
    have hz' : ((z : ZMod p).val : ℤ) = z :=
      (ZMod.val_intCast _).trans (Int.emod_eq_of_lt (by omega) (by omega))
    have hr' : ((r : ZMod p).val : ℤ) = r :=
      (ZMod.val_intCast _).trans (Int.emod_eq_of_lt (by omega) (by omega))
    refine ⟨z, ?_⟩
    rw [heq]
    omega
  · have hy' : (y.val * y.val + y.val) % p = 1 := by
      rw [← ZMod.val_natCast]
      push_cast
      rw [ZMod.natCast_zmod_val, ← pow_two, hy, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨z, hz⟩ := small_check ⟨p, by omega⟩ hp ⟨y.val, y.val_lt⟩ hy'
    refine ⟨z.val, ?_⟩
    rw [ZMod.val_mul, ZMod.val_natCast_of_lt z.isLt]
    exact hz

private lemma golden_middle {p : ℕ} [NeZero p] (hp : 2 ≤ p) (y : ZMod p)
    (hy : y ^ 2 + y = 1) :
    ∃ z : ZMod p, Middle (z + y * z) ∧ Middle (y * z) ∧ Middle (z + z) := by
  obtain ⟨z, hz⟩ := golden_point hp y hy
  refine ⟨z, ?_⟩
  unfold Middle
  rw [ZMod.val_add_of_lt (show z.val + (y * z).val < p by omega),
    ZMod.val_add_of_lt (show z.val + z.val < p by omega)]
  omega

/-! ### Fifth-root colorings and the norm in ℤ[(√5 − 1)/2] -/

/-- Writing r = y z and s = z + r, use the five labels s, s, −r, −2z, −r.
Each lies in the middle half of the cyclic group. -/
private lemma covers_golden {F : ℤ[X]} {p : ℕ} [NeZero p] (hp : 2 ≤ p) (y : ZMod p)
    (hy : y ^ 2 + y = 1) (he : aeval y F = 0) : Covers F := by
  obtain ⟨z, hs, hr, ht⟩ := golden_middle hp y hy
  let r := y * z
  let s := z + r
  let t := z + z
  have hyr : y * r = z - r := by unfold r; linear_combination z * hy
  have hys : y * s = z := by unfold s; rw [mul_add, hyr]; unfold r; abel
  have hyt : y * t = r + r := by unfold t r; rw [mul_add]
  let P := fun x w : ZMod p => (x = s ∧ w = s) ∨ (x = s ∧ w = -r) ∨
    (x = -r ∧ w = -t) ∨ (x = -t ∧ w = -r) ∨ (x = -r ∧ w = s)
  refine covers_of_invariant y (Or.inl he) quarter P s s (Or.inl ⟨rfl, rfl⟩) ?_ ?_
  · intro x w h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, by rw [hys]; unfold s; abel⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [mul_neg, hyr]; unfold s t; abel⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [mul_neg, hyt]; abel⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [mul_neg, hyr]; unfold s t; abel⟩)))
    · exact Or.inl ⟨rfl, by rw [hys]; unfold s; abel⟩
  · intro x w h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hs.separates
    · exact hs.separates
    · exact hr.separates.neg
    · exact ht.separates.neg
    · exact hr.separates.neg

/-- The sum of the five cyclic shifts is the trace operator D² + D − 1. -/
private lemma five_shift {R : Type} [AddCommGroup R] (w : ZMod 5 → R)
    (hs : w 0 + w 1 + w 2 + w 3 + w 4 = 0) :
    aeval (shifts (ZMod 5) R) (X ^ 2 + X - 1 : ℤ[X]) w = 0 := by
  rw [map_sub, map_add, map_pow, aeval_X, map_one, pow_two, LinearMap.sub_apply,
    LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, shifts_apply, add_sub_cancel_right,
    sub_add_cancel]
  have ht : w i + w (i + 1) + w (i + 1 + 1) + w (i - 1 - 1) + w (i - 1) = 0 := by
    fin_cases i
    · exact hs
    · change w 1 + w 2 + w 3 + w 4 + w 0 = 0
      rw [← hs]; abel
    · change w 2 + w 3 + w 4 + w 0 + w 1 = 0
      rw [← hs]; abel
    · change w 3 + w 4 + w 0 + w 1 + w 2 = 0
      rw [← hs]; abel
    · change w 4 + w 0 + w 1 + w 2 + w 3 = 0
      rw [← hs]; abel
  rw [← ht]
  abel

private lemma golden_common {F H : ℤ[X]} {a b : ℤ} {p : ℕ} (hp : p.Prime)
    (hf : F = C a + C b * X + H * (X ^ 2 + X - 1))
    (ha : (a : ZMod p) = 0) (hb : (b : ZMod p) = 0) : Covers F := by
  by_cases hp2 : p = 2
  · subst p
    have ha' : (a : Bits) = 0 := Prod.ext ha ha
    have hb' : (b : Bits) = 0 := Prod.ext hb hb
    exact common_factor hf ha' hb' w5 (five_shift w5 (by decide)) _
      (fun i => bits_sep (s := w5 i) (by fin_cases i <;> decide))
  by_cases hp5 : p = 5
  · subst p
    have he : aeval (2 : ZMod 5) F = 0 := by
      rw [hf, map_add, map_add, map_mul, map_mul, map_sub, map_add, map_pow, aeval_X,
        map_one, aeval_C, aeval_C, show (2 : ZMod 5) ^ 2 + 2 - 1 = 0 by decide, mul_zero,
        add_zero]
      change (a : ZMod 5) + b * 2 = 0
      rw [ha, hb, zero_mul, zero_add]
    exact covers_two (Or.inl he) quarter _ (half_middle 5 (by decide)).separates
  have := hp.two_le
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨s, hs, hd⟩ := triangle_middle p (by omega) hp5
  let w : ZMod 5 → ZMod p := ![s, s, s, -s, -(s + s)]
  have hw : w 0 + w 1 + w 2 + w 3 + w 4 = 0 := by
    change s + s + s + -s + -(s + s) = 0
    abel
  apply common_factor hf ha hb w (five_shift w hw) quarter
  intro i
  fin_cases i
  · exact hs.separates
  · exact hs.separates
  · exact hs.separates
  · exact hs.separates.neg
  · exact hd.separates.neg

private lemma golden_norm {F H : ℤ[X]} {a b : ℤ}
    (hf : F = C a + C b * X + H * (X ^ 2 + X - 1)) (hn : ¬ Covers F) :
    a ^ 2 - a * b - b ^ 2 = 1 ∨ a ^ 2 - a * b - b ^ 2 = -1 := by
  by_contra! h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (show (a ^ 2 - a * b - b ^ 2).natAbs ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  have he : (a : ZMod p) ^ 2 - a * b - (b : ZMod p) ^ 2 = 0 := by
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd)
    push_cast at hc
    exact hc
  apply hn
  by_cases hb : (b : ZMod p) = 0
  · have ha : (a : ZMod p) = 0 := by simpa [hb] using he
    exact golden_common hp hf ha hb
  let y := -(a : ZMod p) / b
  have hy : y ^ 2 + y = 1 := by
    unfold y
    field_simp
    linear_combination he
  apply covers_golden hp.two_le y hy
  rw [hf, map_add, map_add, map_mul, map_mul, map_sub, map_add, map_pow, aeval_X,
    map_one, aeval_C, aeval_C, hy, sub_self, mul_zero, add_zero]
  change (a : ZMod p) + b * y = 0
  rw [show (b : ZMod p) * y = -a by unfold y; field_simp, add_neg_cancel]

/-! ### The fifth and tenth roots restrict the cubic quotient modulo two -/

private def normTerm (s u v : ℤ) := u ^ 2 - u * v - v ^ 2 + s * (u - v)

private lemma golden_remainder (s a b c : ℤ) :
    let u := a + c - 1
    let v := 2 + b - a
    ∃ H, form s 1 a b c =
      C (s + 2 * u - v) + C (3 * v - u) * X + H * (X ^ 2 + X - 1) := by
  dsimp only
  use (X ^ 3 - X ^ 2 - 3 * X + 2) * cubic 1 a b c +
    (2 - X) * (X + C a - 1) - C (2 + b - a)
  simp only [form, five, cubic, map_sub, map_add, map_mul, map_one, map_ofNat]
  ring

private lemma golden_equation {s a b c : ℤ} (hs : s = 1 ∨ s = -1)
    (hn : ¬ Covers (form s 1 a b c)) :
    normTerm s (a + c - 1) (2 + b - a) = 0 := by
  let u := a + c - 1
  let v := 2 + b - a
  obtain ⟨H, he⟩ := golden_remainder s a b c
  have h := golden_norm he hn
  have heq : (s + 2 * u - v) ^ 2 - (s + 2 * u - v) * (3 * v - u) - (3 * v - u) ^ 2 =
      1 + 5 * normTerm s u v := by
    unfold normTerm
    rcases hs with rfl | rfl <;> ring
  dsimp only [u, v] at heq
  rw [heq] at h
  omega

private lemma cubic_mod_four :
    ∀ s a b c : ZMod 4, s = 1 ∨ s = -1 →
      2 * (2 + b) ^ 2 - s * (2 + b) = (2 * a + c) ^ 2 →
      (s - 2 - (2 + b)) * (a + c) + (s - 1 + 2 * (2 + b)) * a = 0 →
      2 * a = 2 * b ∧ 2 * b = 2 * c := by
  decide +kernel

private lemma same_parity {u v : ℤ} (h : 2 * (u : ZMod 4) = 2 * (v : ZMod 4)) :
    u % 2 = v % 2 := by
  have h' : ((2 * u : ℤ) : ZMod 4) = ((2 * v : ℤ) : ZMod 4) := by push_cast; exact h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  omega

/-- Applying the fifth-root norm to the trace polynomial at Y and at −Y
gives two equations. Subtract and divide by two before reducing modulo four. -/
private lemma cubic_parity {s a b c : ℤ} (hs : s = 1 ∨ s = -1)
    (hn : ¬ Covers (form s 1 a b c)) : a % 2 = b % 2 ∧ b % 2 = c % 2 := by
  have href : ¬ Covers (form s 1 (-a) b (-c)) := by
    intro h
    apply hn
    have he : (form s 1 (-a) b (-c)).comp (-X) = form s 1 a b c := by
      simp only [form, five, cubic, add_comp, sub_comp, mul_comp, pow_comp, X_comp, C_comp,
        one_comp, neg_comp, map_neg, ofNat_comp]
      ring
    exact he ▸ h.reflect
  have h1 := golden_equation hs hn
  have h2 := golden_equation hs href
  unfold normTerm at h1 h2
  have hdiff : (s - 2 - (2 + b)) * (a + c) + (s - 1 + 2 * (2 + b)) * a = 0 := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination h1 - h2
  obtain ⟨H, he⟩ := form_remainder s 1 a b c
  have h8 := eight_norm he hn
  have hsq : 2 * (2 + b) ^ 2 - s * (2 + b) = (2 * a + c) ^ 2 := by
    rcases hs with rfl | rfl <;> rcases h8 with h8 | h8 <;> ring_nf at h8 ⊢ <;> omega
  obtain ⟨h, h'⟩ := cubic_mod_four s a b c (by rcases hs with rfl | rfl <;> simp)
    (by simpa using congrArg (fun x : ℤ => (x : ZMod 4)) hsq)
    (by simpa using congrArg (fun x : ℤ => (x : ZMod 4)) hdiff)
  exact ⟨same_parity h, same_parity h'⟩

/-! ### The last two binary certificates -/

private def w7 : ZMod 7 → Bits :=
  ![(1,0), (0,1), (1,1), (1,0), (1,0), (1,0), (1,0)]

private def w15 : ZMod 15 → Bits :=
  ![(0,1), (1,0), (0,1), (0,1), (0,1), (1,1), (0,1), (1,0),
    (1,0), (1,0), (1,0), (1,1), (1,1), (1,1), (1,1)]

private lemma seven_labels :
    aeval (shifts (ZMod 7) Bits) (form 1 1 1 1 1) w7 = 0 := by
  simp only [form, cubic, five, map_add, map_mul, map_sub, map_pow,
    map_one, map_ofNat, aeval_X, one_mul]
  funext i
  fin_cases i <;> decide +kernel

private lemma fifteen_labels :
    aeval (shifts (ZMod 15) Bits) (form 1 1 0 0 0) w15 = 0 := by
  simp only [form, cubic, five, map_add, map_mul, map_sub, map_pow,
    map_zero, map_one, map_ofNat, aeval_X, zero_mul, one_mul, add_zero]
  funext i
  fin_cases i <;> decide +kernel

/-- The cubic quotient reduces to Y³ or Y³ + Y² + Y + 1 modulo two. -/
private lemma cubic_case {s a b c : ℤ} (hs : s = 1 ∨ s = -1) :
    Covers (form s 1 a b c) := by
  by_contra hn
  obtain ⟨ha, hb⟩ := cubic_parity hs hn
  apply hn
  by_cases h : b % 2 = 0
  · apply binary_covers w15 (by decide)
    rw [form_mod_two (d' := 1) (a' := 0) (b' := 0) (c' := 0) hs rfl (by omega) (by omega)
      (by omega)]
    exact fifteen_labels
  · apply binary_covers w7 (by decide)
    rw [form_mod_two (d' := 1) (a' := 1) (b' := 1) (c' := 1) hs rfl (by omega) (by omega)
      (by omega)]
    exact seven_labels

private lemma covered_eight {F : ℤ[X]} (hm : F.Monic)
    (hd : 0 < F.natDegree) (h8 : F.natDegree ≤ 8) : Covers F := by
  by_contra hn
  obtain ⟨s, Q, hs, hQ, hdeg, he⟩ := five_quotient hn hm hd
  apply hn
  rw [he]
  by_cases h : Q.natDegree ≤ 2
  · exact small_quotient hs hQ h
  have h3 : Q.natDegree = 3 := by omega
  have hc := hQ.coeff_natDegree
  rw [h3] at hc
  rw [cubic_coeffs (show Q.natDegree ≤ 3 by omega), hc]
  exact cubic_case hs

/-! ### Real vertices and nonintegral generators -/

/-- Four equal arcs of the circle, using real lifts. -/
private def arc (x : ℝ) : Fin 4 := ⟨(⌊4 * x⌋ % 4).toNat, by omega⟩

private lemma arc_separates {x y s : ℝ} (hs : 1 / 4 ≤ s ∧ s ≤ 3 / 4) (m : ℤ)
    (he : y - x = s + m) : arc x ≠ arc y := by
  intro h
  have hv := congrArg Fin.val h
  change (⌊4 * x⌋ % 4).toNat = (⌊4 * y⌋ % 4).toNat at hv
  have h1 : (⌊4 * x⌋ : ℤ) + 4 * m < ⌊4 * y⌋ := by
    rw [Int.lt_iff_add_one_le, Int.le_floor]
    push_cast
    linarith [Int.floor_le (4 * x)]
  have h2 : (⌊4 * y⌋ : ℤ) < ⌊4 * x⌋ + 4 * m + 4 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one (4 * x)]
  omega

private lemma four_real {a : ℂ} (ha : ‖a‖ = 1) (hr : conj a = a) : Four a := by
  have he : a ^ 2 = 1 := by rw [pow_two, ← norm_one_mul ha, hr]
  have hp (n : ℕ) : a ^ n = 1 ∨ a ^ n = -1 := by
    apply sq_eq_one_iff.mp
    rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
  apply four_of_steps (fun u => arc ((u : ℂ).re / 2))
  intro u v n h
  have hd := congrArg Complex.re h
  rcases hp n with he' | he' <;> rw [he'] at hd <;> simp only [Complex.sub_re,
    Complex.one_re, Complex.neg_re] at hd
  · exact arc_separates (s := 1 / 2) (by norm_num) 0 (by push_cast; linarith)
  · exact arc_separates (s := 1 / 2) (by norm_num) (-1) (by push_cast; linarith)

/-- Every integer relation of a nonintegral complex number is divisible by
one polynomial whose leading coefficient is at least two. -/
private lemma nonintegral_relation {a : ℂ} (ha : ¬ IsIntegral ℤ a) :
    ∃ P : ℤ[X], 2 ≤ P.leadingCoeff ∧ ∀ Q : ℤ[X], aeval a Q = 0 → P ∣ Q := by
  by_cases h : IsAlgebraic ℚ a
  · let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ a)
    have h0 : P ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp
      (minpoly.ne_zero h.isIntegral)
    have haP : aeval a P = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ a)
    have he : aeval a P.primPart = 0 := aeval_primPart_eq_zero h0 haP
    have hall (Q : ℤ[X]) (hQ : aeval a Q = 0) : P.primPart ∣ Q := by
      apply (P.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr
      have hd := Polynomial.map_dvd (algebraMap ℤ ℚ) P.primPart_dvd
      obtain ⟨b, hb, heq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
        (minpoly ℚ a)
      change P.map _ = _ at heq
      rw [Algebra.smul_def, Polynomial.algebraMap_apply] at heq
      have hu : IsUnit (C (algebraMap ℤ ℚ b)) := isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr (by change (b : ℚ) ≠ 0; exact_mod_cast nonZeroDivisors.ne_zero hb))
      rw [heq, hu.dvd_mul_left] at hd
      exact hd.trans (minpoly.dvd ℚ a (by rw [aeval_map_algebraMap, hQ]))
    have hl : P.primPart.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (primPart_ne_zero _)
    have h1 : P.primPart.leadingCoeff ≠ 1 := fun h1 => ha ⟨P.primPart, h1, he⟩
    have hn : P.primPart.leadingCoeff ≠ -1 := fun hn =>
      ha ⟨-P.primPart, by rw [Monic, leadingCoeff_neg, hn, neg_neg], by
        change aeval a (-P.primPart) = 0
        rw [map_neg, he, neg_zero]⟩
    by_cases hpos : 2 ≤ P.primPart.leadingCoeff
    · exact ⟨P.primPart, hpos, hall⟩
    · exact ⟨-P.primPart, by rw [leadingCoeff_neg]; omega,
        fun Q hQ => neg_dvd.mpr (hall Q hQ)⟩
  · refine ⟨C 2, by rw [leadingCoeff_C], fun Q hQ => ?_⟩
    have hz : Q = 0 := by
      by_contra hne
      exact h ⟨Q.map (algebraMap ℤ ℚ),
        by rwa [Polynomial.map_ne_zero_iff (IsFractionRing.injective ℤ ℚ)],
        by rw [aeval_map_algebraMap, hQ]⟩
    exact hz ▸ dvd_zero _

/-- For c ≥ 2 an interval of length c/2 contains an integer. -/
private def tune (c : ℤ) (z : ℝ) : ℝ := (⌈z + c / 4⌉ - z) / c

private lemma tune_spec {c : ℤ} (hc : 2 ≤ c) (z : ℝ) :
    (1 / 4 ≤ tune c z ∧ tune c z ≤ 3 / 4) ∧ ∃ m : ℤ, z + c * tune c z = m := by
  have hl : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hp : (0 : ℝ) < c := by linarith
  unfold tune
  constructor
  · rw [le_div_iff₀ hp, div_le_iff₀ hp]
    constructor
    · linarith [Int.le_ceil (z + c / 4)]
    · linarith [Int.ceil_lt_add_one (z + c / 4)]
  · refine ⟨⌈z + c / 4⌉, ?_⟩
    rw [mul_div_cancel₀ _ hp.ne']
    ring

/-- Choose the label for each power to make the next shifted relation integral. -/
private def weights (P : ℤ[X]) (k : ℕ) : ℝ :=
  if h : P.natDegree ≤ k then
    tune P.leadingCoeff
      (∑ i : Fin P.natDegree, (P.coeff i : ℝ) * weights P (i.val + (k - P.natDegree)))
  else 1 / 2
termination_by k
decreasing_by omega

private lemma weights_bounds {P : ℤ[X]} (hp : 2 ≤ P.leadingCoeff) (k : ℕ) :
    1 / 4 ≤ weights P k ∧ weights P k ≤ 3 / 4 := by
  rw [weights]
  split
  · exact (tune_spec hp _).1
  · norm_num

private def weight (P : ℤ[X]) : ℤ[X] →ₗ[ℤ] ℝ :=
  Polynomial.lsum fun i => LinearMap.toSpanSingleton ℤ ℝ (weights P i)

private lemma weight_monomial (P : ℤ[X]) (a : ℤ) (i : ℕ) :
    weight P (C a * X ^ i) = a * weights P i := by
  rw [weight, C_mul_X_pow_eq_monomial, lsum_apply, sum_monomial_index _ _ (by simp)]
  simp [zsmul_eq_mul]

private lemma weight_shift {P : ℤ[X]} (hp : 2 ≤ P.leadingCoeff) (k : ℕ) :
    ∃ m : ℤ, weight P (P * X ^ k) = m := by
  have he : weight P (P * X ^ k) =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * weights P (i + k) := by
    conv_lhs => arg -1; lhs; rw [P.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← pow_add, weight_monomial]
  rw [he, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, coeff_natDegree]
  have hw : weights P (P.natDegree + k) =
      tune P.leadingCoeff (∑ i : Fin P.natDegree, (P.coeff i : ℝ) * weights P (i.val + k)) := by
    rw [weights, dite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [hw]
  exact (tune_spec hp _).2

private lemma weight_multiple {P : ℤ[X]} (hp : 2 ≤ P.leadingCoeff) (Q : ℤ[X]) :
    ∃ m : ℤ, weight P (P * Q) = m := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR =>
    obtain ⟨m, hm⟩ := hQ
    obtain ⟨n, hn⟩ := hR
    exact ⟨m + n, by rw [mul_add, map_add, hm, hn, Int.cast_add]⟩
  | monomial k c =>
    obtain ⟨m, hm⟩ := weight_shift hp k
    refine ⟨c * m, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, hm,
      zsmul_eq_mul, Int.cast_mul]

/-- Four colors suffice for every nonintegral generator, including the
transcendental case. The argument does not require the unit-circle assumption. -/
theorem chromaticNumber_le_four_of_not_isIntegral (a : ℂ) (ha : ¬ IsIntegral ℤ a) :
    (monomialCayleyGraph a).chromaticNumber ≤ 4 := by
  obtain ⟨P, hp, hrel⟩ := nonintegral_relation ha
  have hrepr (u : Algebra.adjoin ℤ {a}) : ∃ Q : ℤ[X], aeval a Q = (u : ℂ) := by
    obtain ⟨u, hu⟩ := u
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hu
    exact hu
  choose rep hrep using hrepr
  apply four_of_steps (fun v => arc (weight P (rep v)))
  intro u v n he
  have hz : aeval a (rep v - rep u - X ^ n) = 0 := by
    rw [map_sub, map_sub, hrep, hrep, map_pow, aeval_X, he, sub_self]
  obtain ⟨Q, hQ⟩ := hrel _ hz
  obtain ⟨m, hm⟩ := weight_multiple hp Q
  have hw : weight P (X ^ n) = weights P n := by simpa using weight_monomial P 1 n
  rw [← hQ, map_sub, map_sub, hw] at hm
  exact arc_separates (weights_bounds hp n) m (by linarith)

/-! ### Degree bound -/

/-- The trace degree bound also covers odd degree bounds for the generator. -/
theorem chromaticNumber_le_four_of_natDegree_le_17 (α : ℂ) (hα : ‖α‖ = 1)
    (hdeg : (minpoly ℚ α).natDegree ≤ 17) :
    (monomialCayleyGraph α).chromaticNumber ≤ 4 := by
  by_cases hr : conj α = α
  · exact four_real hα hr
  by_cases hi : IsIntegral ℤ α
  · have hb := trace_integral hi
    have h := trace_degree hα hr hi
    exact covered_eight (minpoly.monic hb) (minpoly.natDegree_pos hb) (by omega)
      α hα hr (fun _ => minpoly.isIntegrallyClosed_dvd hb)
  · exact chromaticNumber_le_four_of_not_isIntegral α hi

/-- Four colors suffice through degree 16, with no integrality hypothesis. -/
theorem chromaticNumber_le_four_of_natDegree_le_16 (α : ℂ) (hα : ‖α‖ = 1)
    (hdeg : (minpoly ℚ α).natDegree ≤ 16) :
    (monomialCayleyGraph α).chromaticNumber ≤ 4 :=
  chromaticNumber_le_four_of_natDegree_le_17 α hα (by omega)

/-- Four colors suffice through degree 14, with no integrality hypothesis. -/
theorem chromaticNumber_le_four_of_natDegree_le_14 (α : ℂ) (hα : ‖α‖ = 1)
    (hdeg : (minpoly ℚ α).natDegree ≤ 14) :
    (monomialCayleyGraph α).chromaticNumber ≤ 4 :=
  chromaticNumber_le_four_of_natDegree_le_16 α hα (by omega)

/-- A counterexample on the unit circle must be an algebraic integer of
degree at least 18. -/
theorem counterexample_degree_lower_bound (α : ℂ) (hα : ‖α‖ = 1)
    (h : ¬ (monomialCayleyGraph α).chromaticNumber ≤ 4) :
    IsIntegral ℤ α ∧ 18 ≤ (minpoly ℚ α).natDegree := by
  constructor
  · by_contra hi
    exact h (chromaticNumber_le_four_of_not_isIntegral α hi)
  · have := mt (chromaticNumber_le_four_of_natDegree_le_17 α hα) h
    omega

end

end Arxiv.«2610.09474»

#print axioms Arxiv.«2610.09474».chromaticNumber_le_four_of_not_isIntegral
#print axioms Arxiv.«2610.09474».chromaticNumber_le_four_of_natDegree_le_14
#print axioms Arxiv.«2610.09474».chromaticNumber_le_four_of_natDegree_le_16
#print axioms Arxiv.«2610.09474».chromaticNumber_le_four_of_natDegree_le_17
#print axioms Arxiv.«2610.09474».counterexample_degree_lower_bound
