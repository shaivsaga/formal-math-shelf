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
# Exact return times for OEIS A399658 at prime powers

The walk and the list indexing below are those of Formal Conjectures.
For each prime p dividing 2n + 1, trim the last jump at each label divisible
by p. Counting incoming jumps by their depth proves that the n-th return
occurs within this reduced budget. If 2n + 1 is a power of p and two has
full order, every last exit leads to zero, so the budget is attained.

The main result is `a_eq_of_two_pow_order`. The final section gives the
unconditional families `a_three_pow` and `a_five_pow`.
-/

namespace OeisA399658

/-- The current position and all positions strictly before it, most recent first. -/
structure State where
  position : ℤ
  earlier : List ℤ

/-- The visit number includes the current visit. A jump from zero goes right. -/
def step (s : State) : State :=
  let x := s.position
  let j : ℤ := (s.earlier.count x : ℤ) + 1
  ⟨if 0 < x then x - j else x + j, x :: s.earlier⟩

/-- The walk after the indicated number of jumps. -/
def state : ℕ → State
  | 0 => ⟨0, []⟩
  | t + 1 => step (state t)

/-- Times at zero through the given bound, including the initial time $0$. -/
def zeroTimes (bound : ℕ) : List ℕ :=
  (List.range (bound + 1)).filter fun t => (state t).position == 0

/-- The $n$th return time, or `none` if it exceeds Ferudun's bound $n(n+1)$.
Index $0$ gives the initial time. -/
def a (n : ℕ) : Option ℕ :=
  (zeroTimes (n * (n + 1)))[n]?

open Finset

/-! ### Departure counts and return indices -/

/-- Number of departures from x strictly before jump t. -/
private def used (t : ℕ) (x : ℤ) : ℕ := (state t).earlier.count x

private def jump (x : ℤ) (j : ℕ) : ℤ := if 0 < x then x - j else x + j

private theorem used_succ (t : ℕ) (x : ℤ) :
    used (t + 1) x = used t x + if (state t).position = x then 1 else 0 := by
  simp [used, state, step, List.count_cons]

private theorem step_position (t : ℕ) :
    (state (t + 1)).position = jump (state t).position (used t (state t).position + 1) := by
  simp [state, step, jump, used]

private theorem used_mono {s t : ℕ} (h : s ≤ t) (x : ℤ) : used s x ≤ used t x := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [used_succ]; exact ih.trans (Nat.le_add_right _ _)

private theorem used_before {i t : ℕ} (h : i < t) :
    used i (state i).position + 1 ≤ used t (state i).position := by
  simpa only [used_succ, ite_true] using used_mono (Nat.succ_le_of_lt h) (state i).position

private def arrivals (t : ℕ) (x : ℤ) : Finset ℕ :=
  (range t).filter fun i => (state (i + 1)).position = x

/-- Count visits as arrivals plus the initial visit, or departures plus the current visit. -/
private theorem conservation (t : ℕ) (x : ℤ) :
    (arrivals t x).card + (if (0 : ℤ) = x then 1 else 0) =
      used t x + (if (state t).position = x then 1 else 0) := by
  induction t with
  | zero =>
    rw [show arrivals 0 x = ∅ from filter_empty _, card_empty]
    rfl
  | succ t ih =>
    unfold arrivals at ih ⊢
    rw [card_filter] at ih
    rw [card_filter, sum_range_succ, used_succ]
    omega

private def zerosBefore (t : ℕ) : List ℕ :=
  (List.range t).filter fun i => (state i).position == 0

private theorem zerosBefore_length (t : ℕ) : (zerosBefore t).length = used t 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [used_succ, ← ih]
    unfold zerosBefore
    by_cases h : (state t).position = 0 <;> simp [List.range_succ, h]

private theorem zeroTimes_get {t b : ℕ} (ht : (state t).position = 0) (h : t ≤ b) :
    (zeroTimes b)[used t 0]? = some t := by
  induction b, h using Nat.le_induction with
  | base =>
    have he : zeroTimes t = zerosBefore t ++ [t] := by
      simp [zeroTimes, zerosBefore, List.range_succ, ht]
    rw [he, ← zerosBefore_length]
    exact List.getElem?_concat_length
  | succ b _ ih =>
    have hl : used t 0 < (zeroTimes b).length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at ih
      contradiction
    have he : zeroTimes (b + 1) =
        zeroTimes b ++ [b + 1].filter (fun i => (state i).position == 0) := by
      unfold zeroTimes
      rw [List.range_succ, List.filter_append]
    rw [he, List.getElem?_append_left hl, ih]

/-! ### Labeling jumps by their distance from the end of each list

In coordinates y = n + x, the vertices are 1, …, 2n. A vertex has
min(y, 2n + 1 - y) jumps before trimming. At depth r, the two halves of
the interval map to alternating vertices of the smaller interval. Thus
a landing site and a depth together identify the jump that was taken.
-/

private def sites (n : ℕ) : Finset ℤ := Icc (1 - (n : ℤ)) n

private def label (n : ℕ) (x : ℤ) : ℕ := ((n : ℤ) + x).toNat

private def quota (n : ℕ) (x : ℤ) : ℕ :=
  if 0 < x then ((n : ℤ) + 1 - x).toNat else label n x

/-- Delete the depth-zero jump exactly at the nonunits of the prime-power modulus. -/
private def trim (n p : ℕ) (x : ℤ) : ℕ := if p ∣ label n x then 1 else 0

private def budget (n p : ℕ) (x : ℤ) : ℕ := quota n x - trim n p x

private def depth (n : ℕ) (x : ℤ) (j : ℕ) : ℕ := quota n x - j

variable {n p e : ℕ} {x z : ℤ} {j k : ℕ}

private lemma mem_sites : x ∈ sites n ↔ 1 - (n : ℤ) ≤ x ∧ x ≤ n := mem_Icc

private lemma label_bounds (hx : x ∈ sites n) : 0 < label n x ∧ label n x < 2 * n + 1 := by
  rw [mem_sites] at hx
  unfold label
  omega

private lemma quota_pos : 0 < quota n x ↔ x ∈ sites n := by
  rw [mem_sites]
  unfold quota label
  split <;> omega

private lemma jump_depth_lt (hj : 0 < j) (hq : j ≤ quota n x) :
    depth n x j < quota n (jump x j) := by
  unfold depth quota label jump at *
  split_ifs at * <;> omega

private lemma jump_inj (hj : 0 < j) (hq : j ≤ quota n x)
    (hk : 0 < k) (hr : k ≤ quota n z)
    (hd : depth n x j = depth n z k) (he : jump x j = jump z k) : x = z ∧ j = k := by
  unfold depth at hd
  unfold quota label at hq hr hd
  unfold jump at he
  split_ifs at * <;> omega

private lemma label_jump (hj : 0 < j) (hq : j ≤ quota n x) :
    if 0 < x then label n (jump x j) + (2 * n + 1) = 2 * label n x + depth n x j
    else label n (jump x j) + depth n x j = 2 * label n x := by
  unfold depth quota label jump at *
  split_ifs at * <;> omega

private lemma budget_le : budget n p x ≤ quota n x := Nat.sub_le _ _

private lemma trim_le : trim n p x ≤ 1 := by unfold trim; split <;> omega

private structure PrimeDivisor (n p : ℕ) : Prop where
  prime : p.Prime
  dvd : p ∣ 2 * n + 1

private lemma PrimeDivisor.not_two (h : PrimeDivisor n p) : ¬ p ∣ 2 := by
  intro hd
  have hp := (Nat.prime_dvd_prime_iff_eq h.prime Nat.prime_two).mp hd
  have := h.dvd
  subst p
  omega

private lemma PrimeDivisor.root (h : PrimeDivisor n p) : ¬ p ∣ n := by
  intro hd
  exact h.prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd 2)).mpr h.dvd)

private lemma root_budget (h : PrimeDivisor n p) : budget n p 0 = n := by
  simp [budget, quota, trim, label, h.root]

/-- Every retained last jump lands at a unit modulo p. At a trimmed vertex,
the new last jump changes the doubled label by one, with the sign set by its side. -/
private lemma last_unit (h : PrimeDivisor n p) (hb : 0 < budget n p x) :
    ¬ p ∣ label n (jump x (budget n p x)) := by
  have he := label_jump hb budget_le
  have hr : depth n x (budget n p x) = trim n p x := by
    unfold budget at hb
    unfold depth budget
    omega
  rw [hr] at he
  intro hd
  by_cases hx : p ∣ label n x
  · have hx2 := dvd_mul_of_dvd_right hx 2
    rw [show trim n p x = 1 by simp [trim, hx]] at he
    apply h.prime.not_dvd_one
    split at he
    · apply (Nat.dvd_add_iff_right hx2).mpr
      rw [← he]
      exact dvd_add hd h.dvd
    · apply (Nat.dvd_add_iff_right hd).mpr
      rw [he]
      exact hx2
  · rw [show trim n p x = 0 by simp [trim, hx]] at he
    have h2 : p ∣ 2 * label n x := by
      split at he
      · rw [add_zero] at he
        rw [← he]
        exact dvd_add hd h.dvd
      · rw [add_zero] at he
        exact he ▸ hd
    exact hx ((h.prime.dvd_mul.mp h2).resolve_left h.not_two)

/-- A legal outgoing jump uses a slot of the same depth at its destination. -/
private lemma depth_mem (h : PrimeDivisor n p) (hj : 0 < j) (hb : j ≤ budget n p x) :
    depth n x j ∈ Ico (trim n p (jump x j)) (quota n (jump x j)) := by
  refine mem_Ico.mpr ⟨?_, jump_depth_lt hj (hb.trans budget_le)⟩
  by_cases hd : depth n x j = 0
  · have he : j = budget n p x := by
      have hq : budget n p x ≤ quota n x := budget_le
      unfold depth at hd
      omega
    subst j
    simp [trim, last_unit h hj]
  · exact trim_le.trans (Nat.one_le_iff_ne_zero.mpr hd)

/-- On untrimmed lists the last jump doubles the label modulo 2n + 1. -/
private lemma last_double {m : ℕ} (hm : 2 * n + 1 = m)
    (hx : x ∈ sites n) (hu : ¬ p ∣ label n x) :
    (label n (jump x (budget n p x)) : ZMod m) = 2 * (label n x : ZMod m) := by
  have he := label_jump (quota_pos.mpr hx) le_rfl
  rw [show depth n x (quota n x) = 0 by simp [depth]] at he
  rw [show budget n p x = quota n x by simp [budget, trim, hu]]
  split at he
  · rw [hm, add_zero] at he
    have hw := congrArg (fun a : ℕ => (a : ZMod m)) he
    simpa using hw
  · rw [add_zero] at he
    rw [he]
    simp

/-! ### Why saturation propagates backwards along last exits -/

private def Valid (n p t : ℕ) : Prop := ∀ x, used t x ≤ budget n p x

private def slot (n i : ℕ) : ℕ :=
  depth n (state i).position (used i (state i).position + 1)

variable {t i : ℕ}

private lemma Valid.legal (v : Valid n p t) (hi : i < t) :
    used i (state i).position + 1 ≤ budget n p (state i).position :=
  (used_before hi).trans (v _)

private lemma Valid.maps (v : Valid n p t) (h : PrimeDivisor n p) (x : ℤ) :
    Set.MapsTo (slot n) (arrivals t x : Set ℕ)
      (Ico (trim n p x) (quota n x) : Finset ℕ) := by
  intro i hi
  obtain ⟨hr, he⟩ := mem_filter.mp hi
  rw [← he, step_position]
  exact depth_mem h (Nat.succ_pos _) (v.legal (mem_range.mp hr))

private lemma Valid.inj (v : Valid n p t) (x : ℤ) :
    Set.InjOn (slot n) (arrivals t x : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  obtain ⟨hj, hj'⟩ := mem_filter.mp hj
  rw [step_position] at hi' hj'
  have hij := jump_inj (Nat.succ_pos _)
    ((v.legal (mem_range.mp hi)).trans budget_le) (Nat.succ_pos _)
    ((v.legal (mem_range.mp hj)).trans budget_le) he (hi'.trans hj'.symm)
  obtain ⟨hx, hc⟩ := hij
  rcases lt_trichotomy i j with hij | hij | hij
  · have hlt := used_before hij
    rw [hx] at hlt hc
    omega
  · exact hij
  · have hlt := used_before hij
    rw [hx] at hc
    omega

private lemma Valid.arrivals_le (v : Valid n p t) (h : PrimeDivisor n p) (x : ℤ) :
    (arrivals t x).card ≤ budget n p x := by
  simpa only [Nat.card_Ico, budget] using card_le_card_of_injOn (slot n) (v.maps h x) (v.inj x)

private lemma Valid.stop_at_zero (v : Valid n p t) (h : PrimeDivisor n p)
    (hs : used t (state t).position = budget n p (state t).position) :
    (state t).position = 0 := by
  by_contra hn
  have he := conservation t (state t).position
  rw [ite_eq_right (Ne.symm hn), ite_eq_left rfl] at he
  have := v.arrivals_le h (state t).position
  omega

/-- If the walk is back at the root and a vertex has used its list, its
incoming slots are all filled. Every last edge pointing there has been used. -/
private lemma Valid.propagate (v : Valid n p t) (h : PrimeDivisor n p)
    (hz : (state t).position = 0) (x : ℤ)
    (hs : used t (jump x (budget n p x)) = budget n p (jump x (budget n p x))) :
    used t x = budget n p x := by
  by_cases hb : 0 < budget n p x
  · let y := jump x (budget n p x)
    have hc : (Ico (trim n p y) (quota n y)).card ≤ (arrivals t y).card := by
      rw [Nat.card_Ico]
      have he := conservation t y
      rw [hz] at he
      change used t y = budget n p y at hs
      change budget n p y ≤ _
      omega
    have hsur := surjOn_of_injOn_of_card_le (slot n) (v.maps h y) (v.inj y) hc
    obtain ⟨i, hi, he⟩ := hsur (depth_mem h hb le_rfl)
    obtain ⟨hi, hy⟩ := mem_filter.mp hi
    rw [step_position] at hy
    have hlt := used_before (mem_range.mp hi)
    obtain ⟨hx, hj⟩ := jump_inj (Nat.succ_pos _)
      ((v.legal (mem_range.mp hi)).trans budget_le) hb budget_le he hy
    rw [hx] at hlt hj
    exact le_antisymm (v x) (hj ▸ hlt)
  · have := v x
    omega

/-! ### The last exits lead to the root -/

/-- A unit of full order carries any unit to any other by multiplication
by a nonnegative power. -/
private lemma unit_orbit {m : ℕ} [NeZero m] {a u w : ZMod m}
    (ha : IsUnit a) (ho : orderOf a = Nat.totient m) (hu : IsUnit u) (hw : IsUnit w) :
    ∃ k : ℕ, a ^ k * u = w := by
  have htop : Subgroup.zpowers ha.unit = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ← orderOf_injective _ Units.coeHom_injective ha.unit, Units.coeHom_apply,
      IsUnit.unit_spec, ho]
  have hm : hw.unit * hu.unit⁻¹ ∈ Subgroup.zpowers ha.unit := by
    rw [htop]
    exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hm)
  have h : ha.unit ^ k * hu.unit = hw.unit := by rw [hk, inv_mul_cancel_right]
  exact ⟨k, by simpa only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    using congrArg Units.val h⟩

private lemma unit_of_not_dvd {a : ℕ} (hp : p.Prime) (he : 1 ≤ e) (ha : ¬ p ∣ a) :
    IsUnit (a : ZMod (p ^ e)) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff he,
    Nat.coprime_comm, hp.coprime_iff_not_dvd]
  exact ha

private lemma last_mem (hb : 0 < budget n p x) : jump x (budget n p x) ∈ sites n :=
  quota_pos.mp (Nat.zero_lt_of_lt (jump_depth_lt hb budget_le))

/-- Once the walk stops at zero, trace the unit cycle backwards and then
propagate from that cycle to each nonunit along its last exit. -/
private lemma Valid.exhausted (v : Valid n p t) (h : PrimeDivisor n p)
    (he : 1 ≤ e) (hm : 2 * n + 1 = p ^ e)
    (ho : orderOf (2 : ZMod (p ^ e)) = Nat.totient (p ^ e))
    (hs : used t (state t).position = budget n p (state t).position) :
    ∀ x, used t x = budget n p x := by
  have hz := v.stop_at_zero h hs
  rw [hz] at hs
  have : NeZero (p ^ e) := ⟨by omega⟩
  have hstep (k : ℕ) (x : ℤ) (hx : x ∈ sites n) (hu : ¬ p ∣ label n x)
      (hk : (2 : ZMod (p ^ e)) ^ k * label n x = n) :
      used t x = budget n p x := by
    induction k generalizing x with
    | zero =>
      rw [pow_zero, one_mul] at hk
      have hh := congrArg ZMod.val hk
      rw [ZMod.val_natCast_of_lt ((label_bounds hx).2.trans_eq hm),
        ZMod.val_natCast_of_lt (show n < p ^ e by omega)] at hh
      have hx' : x = 0 := by
        have := (label_bounds hx).1
        unfold label at *
        omega
      rwa [hx']
    | succ k ih =>
      have hb : 0 < budget n p x := by simpa [budget, trim, hu] using quota_pos.mpr hx
      apply v.propagate h hz
      apply ih _ (last_mem hb) (last_unit h hb)
      rw [last_double hm hx hu, ← mul_assoc, ← pow_succ]
      exact hk
  intro x
  by_cases hb : 0 < budget n p x
  · apply v.propagate h hz
    have hu := last_unit h hb
    have h2 := ZMod.isUnit_prime_of_not_dvd (n := p ^ e) Nat.prime_two (by omega)
    rw [Nat.cast_ofNat] at h2
    obtain ⟨k, hk⟩ := unit_orbit h2 ho (unit_of_not_dvd h.prime he hu)
      (unit_of_not_dvd h.prime he h.root)
    exact hstep k _ (last_mem hb) hu hk
  · have := v x
    omega

/-! ### The total budget and existence of a return -/

private def total (n p : ℕ) : ℕ := ∑ x ∈ sites n, budget n p x

private lemma Valid.sum (v : Valid n p t) : ∑ x ∈ sites n, used t x = t := by
  induction t with
  | zero => simp [used, state]
  | succ t ih =>
    have v' : Valid n p t := fun x => (used_mono (Nat.le_succ t) x).trans (v x)
    have hpos := v.legal (Nat.lt_succ_self t)
    have hx : (state t).position ∈ sites n :=
      quota_pos.mp ((Nat.succ_pos _).trans_le (hpos.trans budget_le))
    simp only [used_succ, sum_add_distrib, ih v', sum_ite_eq, hx, ite_true]

private lemma sum_quota (n : ℕ) : ∑ x ∈ sites n, quota n x = n * (n + 1) := by
  induction n with
  | zero => simp [sites]
  | succ n ih =>
    have hs : sites (n + 1) = insert (-(n : ℤ)) (insert ((n : ℤ) + 1) (sites n)) := by
      ext x
      simp only [mem_sites, mem_insert]
      omega
    have ha : -(n : ℤ) ∉ insert ((n : ℤ) + 1) (sites n) := by
      simp only [mem_sites, mem_insert]; omega
    have hb : (n : ℤ) + 1 ∉ sites n := by rw [mem_sites]; omega
    have he (x : ℤ) (hx : x ∈ sites n) : quota (n + 1) x = quota n x + 1 := by
      rw [mem_sites] at hx
      unfold quota label
      split <;> omega
    have hcard : (sites n).card = 2 * n := by rw [sites, Int.card_Icc]; omega
    have hl : quota (n + 1) (-(n : ℤ)) = 1 := by unfold quota label; split <;> omega
    have hr : quota (n + 1) ((n : ℤ) + 1) = 1 := by unfold quota label; split <;> omega
    rw [hs, sum_insert ha, sum_insert hb, hl, hr, sum_congr rfl he, sum_add_distrib,
      ih, sum_const, smul_eq_mul, hcard]
    ring

private lemma sum_trim (n p : ℕ) : ∑ x ∈ sites n, trim n p x = 2 * n / p := by
  unfold trim
  rw [← card_filter, ← Nat.card_multiples]
  symm
  apply card_bij (fun (i : ℕ) _ => (i : ℤ) + 1 - n)
  · intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    refine mem_filter.mpr ⟨mem_sites.mpr (by omega), ?_⟩
    rwa [show label n ((i : ℤ) + 1 - n) = i + 1 by unfold label; omega]
  · intro a _ b _ he
    omega
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    rw [mem_sites] at hx
    unfold label at hd
    refine ⟨((n : ℤ) + x).toNat - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [Nat.sub_add_cancel (show 1 ≤ ((n : ℤ) + x).toNat by omega)]

private lemma total_eq (n p : ℕ) : total n p = n * (n + 1) - 2 * n / p := by
  have he (x : ℤ) (hx : x ∈ sites n) : budget n p x + trim n p x = quota n x :=
    Nat.sub_add_cancel (trim_le.trans (quota_pos.mpr hx))
  have h := sum_congr rfl he
  rw [sum_add_distrib, sum_quota, sum_trim] at h
  unfold total
  omega

private lemma div_eq (he : 1 ≤ e) (hm : 2 * n + 1 = p ^ e) :
    2 * n / p = p ^ (e - 1) - 1 := by
  have hx : 2 * n + 1 = p * p ^ (e - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel he, hm]
  have h := Nat.mul_sub_div 0 p (p ^ (e - 1)) (by omega)
  rw [show p * p ^ (e - 1) - (0 + 1) = 2 * n by omega, Nat.zero_div] at h
  exact h

/-- With a bounded supply of outgoing jumps there is a first time at which
the current list has been consumed. Conservation forces that vertex to be zero.
This argument only needs p to be a prime divisor of 2n + 1. -/
private lemma exists_stop (h : PrimeDivisor n p) :
    ∃ t ≤ total n p, Valid n p t ∧
      used t (state t).position = budget n p (state t).position ∧ a n = some t := by
  by_contra! hfail
  have valid (t : ℕ) (ht : t ≤ total n p + 1) : Valid n p t := by
    induction t with
    | zero => intro x; exact Nat.zero_le _
    | succ t ih =>
      have v := ih (Nat.le_of_succ_le ht)
      have hl : used t (state t).position < budget n p (state t).position := by
        by_contra! hn
        have hs := le_antisymm (v _) hn
        have hz := v.stop_at_zero h hs
        have hle : t ≤ total n p := by omega
        apply hfail t hle v hs
        rw [hz, root_budget h] at hs
        have hbound : total n p ≤ n * (n + 1) := by rw [total_eq]; exact Nat.sub_le _ _
        have hret := zeroTimes_get hz (hle.trans hbound)
        rwa [hs] at hret
      intro x
      rw [used_succ]
      split
      · rename_i hx
        rwa [← hx]
      · exact v x
  have v := valid (total n p + 1) le_rfl
  have hle : total n p + 1 ≤ total n p :=
    v.sum.symm.le.trans (sum_le_sum fun x _ => v x)
  omega

/-- Every prime divisor of the odd modulus gives an upper bound, even when
the multiplication-by-two map has more than one cycle of units. -/
theorem return_time_upper_bound_of_prime_dvd (hp : p.Prime) (hd : p ∣ 2 * n + 1) :
    ∃ t : ℕ, a n = some t ∧ t ≤ n * (n + 1) - 2 * n / p := by
  obtain ⟨t, ht, -, -, ha⟩ := exists_stop (n := n) (p := p) ⟨hp, hd⟩
  exact ⟨t, ha, (total_eq n p) ▸ ht⟩

/-- The n-th return exists within the bound used to define the sequence. -/
theorem return_time_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : ℕ, a n = some t ∧ t ≤ n * (n + 1) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show 2 * n + 1 ≠ 1 by omega)
  obtain ⟨t, ha, ht⟩ := return_time_upper_bound_of_prime_dvd hp hd
  exact ⟨t, ha, ht.trans (Nat.sub_le _ _)⟩

/-! ### Exact prime-power formula -/

/-- The equation with a positive power of a prime already forces n ≥ 1 and p odd.
The return time loses exactly one jump per nonzero multiple of p. -/
theorem a_eq_of_two_pow_order (hp : p.Prime) (he : 1 ≤ e)
    (hm : 2 * n + 1 = p ^ e)
    (ho : orderOf (2 : ZMod (p ^ e)) = Nat.totient (p ^ e)) :
    a n = some (n * (n + 1) - (p ^ (e - 1) - 1)) := by
  have h : PrimeDivisor n p := ⟨hp, hm.symm ▸ dvd_pow_self p (by omega : e ≠ 0)⟩
  obtain ⟨t, -, v, hs, hret⟩ := exists_stop h
  have hall := v.exhausted h he hm ho hs
  have ht : t = total n p := v.sum.symm.trans (sum_congr rfl (fun x _ => hall x))
  rwa [ht, total_eq, div_eq he hm] at hret

/-- In this family the n-th return takes at least n² jumps. -/
theorem return_time_bounds_of_two_pow_order (hp : p.Prime) (he : 1 ≤ e)
    (hm : 2 * n + 1 = p ^ e)
    (ho : orderOf (2 : ZMod (p ^ e)) = Nat.totient (p ^ e)) :
    ∃ t : ℕ, a n = some t ∧ n ^ 2 ≤ t ∧ t ≤ n * (n + 1) := by
  refine ⟨_, a_eq_of_two_pow_order hp he hm ho, ?_, Nat.sub_le _ _⟩
  rw [← div_eq he hm]
  have hd : 2 * n / p ≤ n := by
    have hd := Nat.div_le_div_right (Nat.mul_le_mul_right n hp.two_le) (c := p)
    rwa [Nat.mul_div_cancel_left _ hp.pos] at hd
  rw [Nat.mul_add, Nat.mul_one, pow_two]
  omega

/-- The proposed lower bound for all prime powers for which two is primitive. -/
theorem return_time_lower_bound_of_two_pow_order (hp : p.Prime) (he : 1 ≤ e)
    (hm : 2 * n + 1 = p ^ e)
    (ho : orderOf (2 : ZMod (p ^ e)) = Nat.totient (p ^ e)) :
    ∃ t : ℕ, a n = some t ∧ n ^ 2 ≤ t + 5 * n := by
  obtain ⟨t, ha, hl, -⟩ := return_time_bounds_of_two_pow_order hp he hm ho
  exact ⟨t, ha, hl.trans (Nat.le_add_right _ _)⟩

/-! ### Lifting the order from one prime to all its powers -/

/-- It suffices to check primitivity modulo p and that the Fermat quotient
of two is nonzero modulo p. The latter hypothesis is supplied as an equation
with a witness b so that concrete instances reduce to small integer calculations. -/
theorem orderOf_two_prime_pow_of_lift (hp : p.Prime) (hp2 : p ≠ 2)
    (ho : orderOf (2 : ZMod p) = p - 1)
    (b : ℕ) (hb : 2 ^ (p - 1) = 1 + p * b) (hb' : ¬ p ∣ b)
    (e : ℕ) (he : 1 ≤ e) :
    orderOf (2 : ZMod (p ^ e)) = Nat.totient (p ^ e) := by
  obtain _ | k := e
  · omega
  have hl : orderOf ((2 : ZMod (p ^ (k + 1))) ^ (p - 1)) = p ^ k := by
    have heq : (2 : ZMod (p ^ (k + 1))) ^ (p - 1) = 1 + p * (b : ZMod (p ^ (k + 1))) := by
      exact_mod_cast congrArg (fun a : ℕ => (a : ZMod (p ^ (k + 1)))) hb
    rw [heq]
    simpa only [Int.cast_natCast] using
      ZMod.orderOf_one_add_mul_prime hp hp2 b (by exact_mod_cast hb') k
  have hd : p - 1 ∣ orderOf (2 : ZMod (p ^ (k + 1))) := by
    let f := ZMod.castHom (show p ∣ p ^ (k + 1) from dvd_pow_self p (by omega)) (ZMod p)
    have h := orderOf_map_dvd f.toMonoidHom (2 : ZMod (p ^ (k + 1)))
    change orderOf (f 2) ∣ _ at h
    rwa [map_ofNat, ho] at h
  rw [orderOf_pow_of_dvd (by have := hp.two_le; omega : p - 1 ≠ 0) hd] at hl
  rw [Nat.totient_prime_pow_succ hp, ← hl, Nat.div_mul_cancel hd]

private lemma odd_parameter (h : Odd p) (e : ℕ) :
    2 * ((p ^ e - 1) / 2) + 1 = p ^ e := by
  obtain ⟨k, hk⟩ := h.pow (n := e)
  rw [hk, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

/-- At p = 3 the lifting calculation is the order of 4 = 1 + 3. -/
theorem orderOf_two_three_pow (e : ℕ) (he : 1 ≤ e) :
    orderOf (2 : ZMod (3 ^ e)) = Nat.totient (3 ^ e) := by
  have ho : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  exact orderOf_two_prime_pow_of_lift Nat.prime_three (by decide) ho 1
    (by decide) (by decide) e he

/-- Exact return times for the powers of three, starting at indices 1, 4, 13, 40, 121 and 364. -/
theorem a_three_pow (e : ℕ) (he : 1 ≤ e) :
    let n := (3 ^ e - 1) / 2
    a n = some (n * (n + 1) - (3 ^ (e - 1) - 1)) :=
  a_eq_of_two_pow_order Nat.prime_three he (odd_parameter (by decide : Odd 3) e)
    (orderOf_two_three_pow e he)

theorem return_time_lower_bound_three_pow (e : ℕ) (he : 1 ≤ e) :
    let n := (3 ^ e - 1) / 2
    ∃ t : ℕ, a n = some t ∧ n ^ 2 ≤ t + 5 * n :=
  return_time_lower_bound_of_two_pow_order Nat.prime_three he (odd_parameter (by decide : Odd 3) e)
    (orderOf_two_three_pow e he)

/-- At p = 5 the lifting calculation uses 16 = 1 + 5 · 3. -/
theorem orderOf_two_five_pow (e : ℕ) (he : 1 ≤ e) :
    orderOf (2 : ZMod (5 ^ e)) = Nat.totient (5 ^ e) := by
  have ho : orderOf (2 : ZMod 5) = 2 ^ (1 + 1) := orderOf_eq_prime_pow (by decide) (by decide)
  exact orderOf_two_prime_pow_of_lift Nat.prime_five (by decide) ho 3 (by decide) (by decide) e he

/-- The same lifting argument gives a second unconditional infinite family. -/
theorem a_five_pow (e : ℕ) (he : 1 ≤ e) :
    let n := (5 ^ e - 1) / 2
    a n = some (n * (n + 1) - (5 ^ (e - 1) - 1)) :=
  a_eq_of_two_pow_order Nat.prime_five he (odd_parameter (by decide : Odd 5) e)
    (orderOf_two_five_pow e he)

theorem return_time_lower_bound_five_pow (e : ℕ) (he : 1 ≤ e) :
    let n := (5 ^ e - 1) / 2
    ∃ t : ℕ, a n = some t ∧ n ^ 2 ≤ t + 5 * n :=
  return_time_lower_bound_of_two_pow_order Nat.prime_five he (odd_parameter (by decide : Odd 5) e)
    (orderOf_two_five_pow e he)

example : a 364 = some 132618 := a_three_pow 6 (by decide)
example : a 12 = some 152 := a_five_pow 2 (by decide)

end OeisA399658

#print axioms OeisA399658.return_time_upper_bound_of_prime_dvd
#print axioms OeisA399658.return_time_exists
#print axioms OeisA399658.a_eq_of_two_pow_order
#print axioms OeisA399658.return_time_bounds_of_two_pow_order
#print axioms OeisA399658.return_time_lower_bound_of_two_pow_order
#print axioms OeisA399658.orderOf_two_prime_pow_of_lift
#print axioms OeisA399658.orderOf_two_three_pow
#print axioms OeisA399658.a_three_pow
#print axioms OeisA399658.return_time_lower_bound_three_pow
#print axioms OeisA399658.orderOf_two_five_pow
#print axioms OeisA399658.a_five_pow
#print axioms OeisA399658.return_time_lower_bound_five_pow
