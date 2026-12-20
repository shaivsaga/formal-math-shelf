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

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace Arxiv.«2606.11069»

/-- The number of ordered pairs $(a, a')$ in $A^2$ with $a + a' \equiv n \pmod{m}$. -/
def sigma (m : ℕ) (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun p => (p.1 + p.2) % m = n).card

/-- $A \subseteq [0, m - 1]$ represents every residue modulo `m` between $1$ and `r` times. -/
def IsBounded (m r : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range m ∧ ∀ n < m, 1 ≤ sigma m A n ∧ sigma m A n ≤ r

/-- The Ruzsa number $R_m$: the least `r` for which some set `A` is `r`-bounded. -/
noncomputable def ruzsaNumber (m : ℕ) : ℕ := sInf {r | ∃ A, IsBounded m r A}

/-- The family $\mathcal{A}_m$ of sets that attain the Ruzsa number $R_m$. -/
def extremalSets (m : ℕ) : Set (Finset ℕ) := {A | IsBounded m (ruzsaNumber m) A}

/-- The distance from $a \in A$ to the next element of `A`, going around modulo `m`. -/
noncomputable def gap (m : ℕ) (A : Finset ℕ) (a : ℕ) : ℕ :=
  sInf {d | 0 < d ∧ (a + d) % m ∈ A}

/-- The largest cyclic gap $G(A)$ of $A \subseteq [0, m - 1]$. -/
noncomputable def largestGap (m : ℕ) (A : Finset ℕ) : ℕ := A.sup (gap m A)

/-- The proportion $p_m(A)$ of even elements in `A`. -/
noncomputable def evenProportion (A : Finset ℕ) : ℝ := ((A.filter Even).card : ℝ) / A.card

open Finset

variable {m r n : ℕ} {A : Finset ℕ}

/-! ### Counting representations and attaining the infimum -/

theorem IsBounded.rep (h : IsBounded m r A) (hn : n < m) :
    ∃ a ∈ A, ∃ b ∈ A, (a + b) % m = n := by
  obtain ⟨⟨a, b⟩, hp⟩ := card_pos.mp (show 0 < sigma m A n from (h.2 n hn).1)
  obtain ⟨hab, he⟩ := mem_filter.mp hp
  exact ⟨a, (mem_product.mp hab).1, b, (mem_product.mp hab).2, he⟩

theorem IsBounded.nonempty (h : IsBounded m r A) (hm : 0 < m) : A.Nonempty := by
  obtain ⟨a, ha, _⟩ := h.rep hm
  exact ⟨a, ha⟩

/-- Given a first coordinate and a target, at most one second coordinate is possible. -/
theorem sigma_le_card (hA : A ⊆ range m) (n : ℕ) : sigma m A n ≤ A.card := by
  unfold sigma
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq (he : a = c)
    subst c
    obtain ⟨hp', hb⟩ := mem_filter.mp hp
    obtain ⟨hq', hd⟩ := mem_filter.mp hq
    have hmod : a + b ≡ a + d [MOD m] := hb.trans hd.symm
    have hbd := (Nat.ModEq.add_left_cancel' a hmod).eq_of_lt_of_lt
      (mem_range.mp (hA (mem_product.mp hp').2)) (mem_range.mp (hA (mem_product.mp hq').2))
    exact Prod.ext rfl hbd

theorem isBounded_range (m : ℕ) : IsBounded m m (range m) := by
  refine ⟨Subset.rfl, fun n hn => ⟨?_, by simpa using sigma_le_card (m := m) Subset.rfl n⟩⟩
  apply card_pos.mpr
  exact ⟨(0, n), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hn⟩,
    by simp [Nat.mod_eq_of_lt hn]⟩⟩

theorem IsBounded.ruzsaNumber_le (h : IsBounded m r A) : ruzsaNumber m ≤ r :=
  Nat.sInf_le (s := {q | ∃ B, IsBounded m q B}) ⟨A, h⟩

theorem extremalSets_nonempty (m : ℕ) : (extremalSets m).Nonempty := by
  have hs : {r | ∃ A, IsBounded m r A}.Nonempty := ⟨m, range m, isBounded_range m⟩
  exact Nat.sInf_mem hs

theorem ruzsaNumber_zero : ruzsaNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero (isBounded_range 0).ruzsaNumber_le

theorem extremalSets_zero : extremalSets 0 = {∅} := by
  ext A
  change IsBounded 0 (ruzsaNumber 0) A ↔ A = ∅
  simp [IsBounded]

theorem sum_sigma (hm : 0 < m) (A : Finset ℕ) :
    ∑ n ∈ range m, sigma m A n = A.card ^ 2 := by
  rw [sq, ← card_product]
  exact (card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => (p.1 + p.2) % m)
    (s := A ×ˢ A) (t := range m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))).symm

theorem IsBounded.sigma_bounds (h : IsBounded m r A) {S : Finset ℕ} (hs : S ⊆ range m) :
    S.card ≤ ∑ n ∈ S, sigma m A n ∧ ∑ n ∈ S, sigma m A n ≤ r * S.card := by
  constructor
  · simpa using sum_le_sum (s := S) (f := fun _ => 1) (g := sigma m A)
      (fun n hn => (h.2 n (mem_range.mp (hs hn))).1)
  · simpa [mul_comm] using sum_le_sum (s := S) (f := sigma m A) (g := fun _ => r)
      (fun n hn => (h.2 n (mem_range.mp (hs hn))).2)

theorem IsBounded.card_bounds (h : IsBounded m r A) :
    m ≤ A.card ^ 2 ∧ A.card ^ 2 ≤ r * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hA : A = ∅ := by simpa using h.1
    simp [hA]
  · simpa only [card_range, sum_sigma hm A] using h.sigma_bounds (S := range m) Subset.rfl

/-- A non-diagonal pair gives two ordered representations. -/
theorem two_le_sigma_of_ne {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (he : (a + b) % m = n) : 2 ≤ sigma m A n := by
  refine one_lt_card.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, he⟩,
    (b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, ?_⟩, fun hp => hne (congrArg Prod.fst hp)⟩
  exact (congrArg (· % m) (add_comm b a)).trans he

/-- At most one residue per element can evade the double-counting lower bound. -/
theorem IsBounded.twice_modulus_le (h : IsBounded m r A) : 2 * m ≤ A.card ^ 2 + A.card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let D := A.image (fun a => (a + a) % m)
  have hD : D.card ≤ A.card := card_image_le
  have hc : ∀ n ∈ range m, 2 ≤ sigma m A n + if n ∈ D then 1 else 0 := by
    intro n hn
    obtain ⟨a, ha, b, hb, he⟩ := h.rep (mem_range.mp hn)
    split
    · have := (h.2 n (mem_range.mp hn)).1
      omega
    · rename_i hnD
      have hab : a ≠ b := by
        rintro rfl
        exact hnD (mem_image.mpr ⟨a, ha, he⟩)
      exact two_le_sigma_of_ne ha hb hab he
  have hs := sum_le_sum hc
  rw [sum_add_distrib, sum_sigma hm A, ← sum_filter] at hs
  simp only [sum_const, smul_eq_mul, mul_one, card_range] at hs
  have ht : ((range m).filter (· ∈ D)).card ≤ D.card :=
    card_le_card fun _ hx => (mem_filter.mp hx).2
  omega

theorem IsBounded.sqrt_bounds (h : IsBounded m r A) :
    Real.sqrt m ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ Real.sqrt ((r : ℝ) * m) := by
  constructor
  · apply (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
    exact_mod_cast h.card_bounds.1
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast h.card_bounds.2

/-! ### Separating even and odd residues -/

theorem card_range_even (hm : Even m) :
    ((range m).filter Even).card = m / 2 := by
  have hmod := Nat.even_iff.mp hm
  rw [← card_range (m / 2)]
  refine card_bij' (fun (n : ℕ) _ => n / 2) (fun (i : ℕ) _ => 2 * i) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range, Nat.even_iff] at hn
    exact mem_range.mpr (by omega)
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_filter, mem_range, Nat.even_iff]
    omega
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2.two_dvd
  · intro i _
    omega

theorem card_range_odd (hm : Even m) :
    ((range m).filter (fun n => ¬Even n)).card = m / 2 := by
  have h := card_filter_add_card_filter_not (s := range m) Even
  rw [card_range_even hm, card_range] at h
  have := Nat.even_iff.mp hm
  omega

theorem even_mod_iff (hm : Even m) (n : ℕ) : Even (n % m) ↔ Even n := by
  rw [Nat.even_iff, Nat.even_iff, Nat.mod_mod_of_dvd n hm.two_dvd]

theorem sum_sigma_even (hm : 0 < m) (hev : Even m) (A : Finset ℕ) :
    ∑ n ∈ (range m).filter Even, sigma m A n =
      (A.filter Even).card ^ 2 + (A.filter (fun a => ¬Even a)).card ^ 2 := by
  unfold sigma
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun p : ℕ × ℕ => (p.1 + p.2) % m),
    sq, sq, ← filter_product_card A A Even Even]
  apply congrArg Finset.card
  apply filter_congr
  intro p _
  rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt _ hm), even_mod_iff hev,
    Nat.even_add, eq_iff_iff]

theorem sum_sigma_odd (hm : 0 < m) (hev : Even m) (A : Finset ℕ) :
    ∑ n ∈ (range m).filter (fun n => ¬Even n), sigma m A n =
      2 * (A.filter Even).card * (A.filter (fun a => ¬Even a)).card := by
  have h := sum_filter_add_sum_filter_not (range m) Even (sigma m A)
  rw [sum_sigma_even hm hev, sum_sigma hm,
    ← card_filter_add_card_filter_not (s := A) Even] at h
  nlinarith only [h]

theorem IsBounded.two_le_sigma_odd (h : IsBounded m r A) (hev : Even m)
    (hn : n < m) (ho : ¬Even n) : 2 ≤ sigma m A n := by
  obtain ⟨a, ha, b, hb, he⟩ := h.rep hn
  apply two_le_sigma_of_ne ha hb _ he
  rintro rfl
  exact ho (he ▸ (even_mod_iff hev _).mpr (show Even (a + a) from ⟨a, rfl⟩))

theorem IsBounded.parity_bounds (h : IsBounded m r A) (hm : 0 < m) (hev : Even m) :
    let e := (A.filter Even).card
    let o := (A.filter (fun a => ¬Even a)).card
    (m / 2 ≤ e ^ 2 + o ^ 2 ∧ e ^ 2 + o ^ 2 ≤ r * (m / 2)) ∧
    (m ≤ 2 * e * o ∧ 2 * e * o ≤ r * (m / 2)) := by
  have he := h.sigma_bounds (filter_subset Even (range m))
  have ho := h.sigma_bounds (filter_subset (fun n => ¬Even n) (range m))
  have hlo := sum_le_sum (s := (range m).filter (fun n => ¬Even n))
    (f := fun _ => 2) (g := sigma m A)
    (fun n hn => h.two_le_sigma_odd hev (mem_range.mp (mem_filter.mp hn).1) (mem_filter.mp hn).2)
  rw [card_range_even hev, sum_sigma_even hm hev] at he
  rw [card_range_odd hev, sum_sigma_odd hm hev] at ho
  rw [sum_const, smul_eq_mul, card_range_odd hev, mul_comm, Nat.mul_div_cancel' hev.two_dvd,
    sum_sigma_odd hm hev] at hlo
  exact ⟨he, hlo, ho.2⟩

/-- The swapped representation on odd residues improves the ratio of the two totals
to at most r/2. This controls the bias uniformly in the modulus at a fixed cap. -/
theorem IsBounded.evenProportion_bound (h : IsBounded m r A) (hm : 0 < m) (hev : Even m) :
    |evenProportion A - 1 / 2| ≤ Real.sqrt (((r : ℝ) - 2) / (4 * (r + 2))) := by
  let e := (A.filter Even).card
  let o := (A.filter (fun a => ¬Even a)).card
  have hk : e + o = A.card := card_filter_add_card_filter_not Even
  have hpos : 0 < e + o := hk.symm ▸ card_pos.mpr (h.nonempty hm)
  have hk' : 0 < (e : ℝ) + o := by exact_mod_cast hpos
  have hratio : 2 * (e ^ 2 + o ^ 2) ≤ r * (2 * e * o) := by
    obtain ⟨⟨_, hu⟩, hl, _⟩ := h.parity_bounds hm hev
    calc
      _ ≤ 2 * (r * (m / 2)) := Nat.mul_le_mul_left _ hu
      _ = r * m := by rw [mul_left_comm, Nat.mul_div_cancel' hev.two_dvd]
      _ ≤ _ := Nat.mul_le_mul_left r hl
  have hreal : 2 * ((e : ℝ) ^ 2 + (o : ℝ) ^ 2) ≤ r * (2 * (e : ℝ) * o) := by
    exact_mod_cast hratio
  unfold evenProportion
  rw [← hk, Nat.cast_add]
  apply Real.abs_le_sqrt
  change ((e : ℝ) / (e + (o : ℝ)) - 1 / 2) ^ 2 ≤ _
  field_simp
  linarith only [hreal]

/-! ### A gap controls all the nearby representation counts -/

private def step (m a b : ℕ) : ℕ := if a < b then b - a else m + b - a

private theorem step_spec {a b : ℕ} (ha : a < m) (hb : b < m) :
    0 < step m a b ∧ step m a b ≤ m ∧ a + step m a b ≡ b [MOD m] := by
  unfold step
  split
  · exact ⟨by omega, by omega, by rw [show a + (b - a) = b by omega]⟩
  · exact ⟨by omega, by omega, by
      rw [show a + (m + b - a) = m + b by omega]
      exact Nat.add_modEq_left⟩

theorem IsBounded.gap_mem (h : IsBounded m r A) {a : ℕ} (ha : a ∈ A) :
    0 < gap m A a ∧ (a + gap m A a) % m ∈ A := by
  have hat := mem_range.mp (h.1 ha)
  apply Nat.sInf_mem (s := {d | 0 < d ∧ (a + d) % m ∈ A})
  exact ⟨m, by omega, by simpa [Nat.mod_eq_of_lt hat] using ha⟩

private theorem IsBounded.step_bounds (h : IsBounded m r A) {a b : ℕ} (ha : a ∈ A)
    (hb : b ∈ A) :
    gap m A a ≤ step m a b ∧ step m a b ≤ m ∧ a + step m a b ≡ b [MOD m] := by
  have hbt := mem_range.mp (h.1 hb)
  obtain ⟨hp, hle, he⟩ := step_spec (mem_range.mp (h.1 ha)) hbt
  refine ⟨Nat.sInf_le (s := {d | 0 < d ∧ (a + d) % m ∈ A}) ⟨hp, ?_⟩, hle, he⟩
  change (a + step m a b) % m = b % m at he
  rwa [he, Nat.mod_eq_of_lt hbt]

/-- Place the origin at a member of the basis. For a pair representing 2a+t,
the two positive forward distances sum to at most m+t, and each is at least the gap.
The first distance determines the whole pair. -/
theorem IsBounded.sigma_gap_bound (h : IsBounded m r A) {a t : ℕ} (ha : a ∈ A)
    (ht : 0 < t) :
    sigma m A ((a + a + t) % m) ≤ m + t + 1 - 2 * gap m A a := by
  unfold sigma
  rw [← card_range (m + t + 1 - 2 * gap m A a)]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => step m a p.1 - gap m A a)
  · rintro ⟨b, c⟩ hp
    obtain ⟨hbc, he⟩ := mem_filter.mp hp
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    obtain ⟨hgb, hmb, hsb⟩ := h.step_bounds ha hb
    obtain ⟨hgc, hmc, hsc⟩ := h.step_bounds ha hc
    have hs : step m a b + step m a c ≡ m + t [MOD m] := by
      apply Nat.ModEq.add_left_cancel' (a + a)
      rw [show a + a + (step m a b + step m a c) =
        a + step m a b + (a + step m a c) by omega]
      exact ((hsb.add hsc).trans (show b + c ≡ a + a + t [MOD m] from he)).trans
        (Nat.ModEq.add_left (a + a) Nat.add_modEq_left.symm)
    have hsle := hs.le_of_lt_add (by dsimp at hmb hmc; omega)
    exact mem_range.mpr (by dsimp at *; omega)
  · rintro ⟨b, c⟩ hp ⟨d, e⟩ hq hdist
    obtain ⟨hbc, he⟩ := mem_filter.mp hp
    obtain ⟨hde, hf⟩ := mem_filter.mp hq
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    obtain ⟨hd, he'⟩ := mem_product.mp hde
    obtain ⟨hgb, _, hsb⟩ := h.step_bounds ha hb
    obtain ⟨hgd, _, hsd⟩ := h.step_bounds ha hd
    have hstep : step m a b = step m a d := by dsimp at *; omega
    rw [hstep] at hsb
    have hbd := (hsb.symm.trans hsd).eq_of_lt_of_lt
      (mem_range.mp (h.1 hb)) (mem_range.mp (h.1 hd))
    change b = d at hbd
    subst d
    have hce := (Nat.ModEq.add_left_cancel' b (show b + c ≡ b + e [MOD m] from
      he.trans hf.symm)).eq_of_lt_of_lt (mem_range.mp (h.1 hc)) (mem_range.mp (h.1 he'))
    exact Prod.ext rfl hce

theorem IsBounded.gap_sigma (h : IsBounded m r A) {a : ℕ} (ha : a ∈ A) :
    2 * gap m A a + sigma m A ((a + a + 1) % m) ≤ m + 2 := by
  have hm : 0 < m := Nat.zero_lt_of_lt (mem_range.mp (h.1 ha))
  have hpos := (h.2 _ (Nat.mod_lt (a + a + 1) hm)).1
  have hle := h.sigma_gap_bound ha (show 0 < 1 by omega)
  omega

theorem IsBounded.largestGap_bound (h : IsBounded m r A) : 2 * largestGap m A ≤ m + 1 := by
  suffices largestGap m A ≤ (m + 1) / 2 by omega
  refine Finset.sup_le_iff.mpr fun a ha => ?_
  have hm : 0 < m := Nat.zero_lt_of_lt (mem_range.mp (h.1 ha))
  have hpos := (h.2 _ (Nat.mod_lt (a + a + 1) hm)).1
  have hle := h.gap_sigma ha
  omega

theorem IsBounded.gap_ratio (h : IsBounded m r A) (hm : 0 < m) :
    (largestGap m A : ℝ) / m ≤ 1 / 2 + 1 / (2 * m : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hle : 2 * (largestGap m A : ℝ) ≤ m + 1 := by exact_mod_cast h.largestGap_bound
  field_simp
  linarith only [hle]

/-! ### Transport along residue permutations -/

/-- An injective relabeling of the elements and their sums preserves both bounds.
The relabeling of the sums can differ from the one on the basis. -/
theorem IsBounded.transport (h : IsBounded m r A) (f g : ℕ → ℕ)
    (hf : ∀ x < m, f x < m) (hg : ∀ x < m, g x < m)
    (hfi : ∀ x < m, ∀ y < m, f x = f y → x = y)
    (hgi : ∀ x < m, ∀ y < m, g x = g y → x = y)
    (hfg : ∀ x < m, ∀ y < m, (f x + f y) % m = g ((x + y) % m)) :
    IsBounded m r (A.image f) ∧ (A.image f).card = A.card := by
  have ltA : ∀ x ∈ A, x < m := fun _ hx => mem_range.mp (h.1 hx)
  have hinj : Set.InjOn f A := fun x hx y hy => hfi x (ltA x hx) y (ltA y hy)
  have hperm : (range m).image g = range m := by
    refine eq_of_subset_of_card_le ?_ (le_of_eq (card_image_of_injOn ?_).symm)
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (hg _ (mem_range.mp hx))
    · exact fun x hx y hy => hgi x (mem_range.mp hx) y (mem_range.mp hy)
  refine ⟨⟨?_, ?_⟩, card_image_of_injOn hinj⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (hf _ (ltA x hx))
  · intro n hn
    have hgn : n ∈ (range m).image g := hperm.symm ▸ mem_range.mpr hn
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hgn
    have hzt := mem_range.mp hz
    have hm : 0 < m := Nat.zero_lt_of_lt hzt
    have hcount : sigma m A z = sigma m (A.image f) (g z) := by
      unfold sigma
      refine card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hp
        obtain ⟨hxy, he⟩ := mem_filter.mp hp
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩,
          (hfg _ (ltA _ hx) _ (ltA _ hy)).trans (congrArg g he)⟩
      · intro p hp q hq hpq
        obtain ⟨hpx, hpy⟩ := mem_product.mp (mem_filter.mp hp).1
        obtain ⟨hqx, hqy⟩ := mem_product.mp (mem_filter.mp hq).1
        exact Prod.ext (hinj hpx hqx (congrArg Prod.fst hpq)) (hinj hpy hqy (congrArg Prod.snd hpq))
      · rintro ⟨u, v⟩ hp
        obtain ⟨huv, he⟩ := mem_filter.mp hp
        obtain ⟨hu, hv⟩ := mem_product.mp huv
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (show u ∈ A.image f from hu)
        obtain ⟨y, hy, rfl⟩ := mem_image.mp (show v ∈ A.image f from hv)
        refine ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩, rfl⟩
        exact hgi _ (Nat.mod_lt _ hm) z hzt ((hfg _ (ltA _ hx) _ (ltA _ hy)).symm.trans he)
    rw [← hcount]
    exact h.2 z hzt

theorem IsBounded.translate (h : IsBounded m r A) (t : ℕ) :
    IsBounded m r (A.image (fun x => (x + t) % m)) ∧
      (A.image (fun x => (x + t) % m)).card = A.card := by
  refine h.transport _ (fun n => (n + (t + t)) % m)
    (fun _ hx => Nat.mod_lt _ (Nat.zero_lt_of_lt hx))
    (fun _ hx => Nat.mod_lt _ (Nat.zero_lt_of_lt hx)) ?_ ?_ ?_
  · exact fun _ hx _ hy he => (Nat.ModEq.add_right_cancel' t he).eq_of_lt_of_lt hx hy
  · exact fun _ hx _ hy he => (Nat.ModEq.add_right_cancel' (t + t) he).eq_of_lt_of_lt hx hy
  · intro x _ y _
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, show x + t + (y + t) = x + y + (t + t) by omega]

private theorem reflected_add {x : ℕ} (hx : x < m) : x + (m - x) % m ≡ 0 [MOD m] := by
  change (x + (m - x) % m) % m = 0 % m
  rw [Nat.add_mod_mod, Nat.add_sub_of_le hx.le, Nat.mod_self, Nat.zero_mod]

theorem IsBounded.reflect (h : IsBounded m r A) :
    IsBounded m r (A.image (fun x => (m - x) % m)) ∧
      (A.image (fun x => (m - x) % m)).card = A.card := by
  have hinj : ∀ x < m, ∀ y < m, (m - x) % m = (m - y) % m → x = y := by
    intro x hx y hy he
    have hs := reflected_add hx
    rw [he] at hs
    exact (Nat.ModEq.add_right_cancel' _ (hs.trans (reflected_add hy).symm)).eq_of_lt_of_lt hx hy
  refine h.transport _ (fun n => (m - n) % m)
    (fun _ hx => Nat.mod_lt _ (Nat.zero_lt_of_lt hx))
    (fun _ hx => Nat.mod_lt _ (Nat.zero_lt_of_lt hx)) hinj hinj ?_
  intro x hx y hy
  have hm := Nat.zero_lt_of_lt hx
  have hs : x + y + ((m - x) % m + (m - y) % m) ≡ 0 [MOD m] := by
    rw [show x + y + ((m - x) % m + (m - y) % m) =
      x + (m - x) % m + (y + (m - y) % m) by omega]
    exact (reflected_add hx).add (reflected_add hy)
  have ht := Nat.ModEq.add_left_cancel (Nat.mod_modEq (x + y) m).symm
    (hs.trans (reflected_add (Nat.mod_lt (x + y) hm)).symm)
  exact (Nat.mod_modEq _ _ |>.trans ht).eq_of_lt_of_lt (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)

/-! ### A two-block basis for every positive modulus -/

/-- Small digits together with positive multiples of the radix. -/
def radixBasis (m d : ℕ) : Finset ℕ :=
  range d ∪ (((range ((m - 1) / d + 1)).erase 0).image (fun i => d * i))

theorem radixBasis_isBounded {d : ℕ} (hd : 0 < d) (hdm : d ≤ m) :
    IsBounded m (d + (m - 1) / d) (radixBasis m d) := by
  have hsub : radixBasis m d ⊆ range m := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_range.mpr ((mem_range.mp hx).trans_le hdm)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hi' := mem_range.mp (mem_erase.mp hi).2
      have hle : i ≤ (m - 1) / d := by omega
      have := (Nat.mul_le_mul_left d hle).trans (Nat.mul_div_le (m - 1) d)
      exact mem_range.mpr (by omega)
  have hcard : (radixBasis m d).card ≤ d + (m - 1) / d := by
    refine (card_union_le _ _).trans (Nat.add_le_add (le_of_eq (card_range _))
      (card_image_le.trans ?_))
    rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos _)), card_range]
    exact le_rfl
  refine ⟨hsub, fun n hn => ⟨?_, (sigma_le_card hsub n).trans hcard⟩⟩
  have hsmall : n % d ∈ radixBasis m d := mem_union_left _ (mem_range.mpr (Nat.mod_lt _ hd))
  have hlarge : d * (n / d) ∈ radixBasis m d := by
    by_cases he : n / d = 0
    · exact mem_union_left _ (mem_range.mpr (by simpa [he] using hd))
    · have hle := Nat.div_le_div_right (c := d) (show n ≤ m - 1 by omega)
      exact mem_union_right _ (mem_image.mpr ⟨n / d, mem_erase.mpr
        ⟨he, mem_range.mpr (by omega)⟩, rfl⟩)
  apply card_pos.mpr
  exact ⟨(n % d, d * (n / d)), mem_filter.mpr ⟨mem_product.mpr ⟨hsmall, hlarge⟩,
    by dsimp; rw [Nat.mod_add_div, Nat.mod_eq_of_lt hn]⟩⟩

theorem ruzsaNumber_le_radix {d : ℕ} (hd : 0 < d) (hdm : d ≤ m) :
    ruzsaNumber m ≤ d + (m - 1) / d :=
  (radixBasis_isBounded hd hdm).ruzsaNumber_le

/-! ### A local test for distinct extremal cardinalities -/

/-- At the sums affected by the insertion of x, precisely one or two new ordered pairs occur. -/
theorem sigma_insert_at {x b : ℕ} (hs : A ⊆ range m) (hx : x < m) (hxA : x ∉ A)
    (hb : b ∈ insert x A) :
    sigma m (insert x A) ((x + b) % m) =
      sigma m A ((x + b) % m) + if b = x then 1 else 2 := by
  let S := (A ×ˢ A).filter (fun p => (p.1 + p.2) % m = (x + b) % m)
  have hlt : ∀ z ∈ insert x A, z < m := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · exact mem_range.mp (hs hz)
  have he : ((insert x A ×ˢ insert x A).filter
      (fun p => (p.1 + p.2) % m = (x + b) % m)) = insert (x, b) (insert (b, x) S) := by
    ext ⟨u, v⟩
    constructor
    · intro hp
      obtain ⟨huv, hsum⟩ := mem_filter.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      change u + v ≡ x + b [MOD m] at hsum
      rcases mem_insert.mp (show u ∈ insert x A from hu) with rfl | hu'
      · have hvb := (Nat.ModEq.add_left_cancel' _ hsum).eq_of_lt_of_lt
          (hlt _ hv) (hlt _ hb)
        exact mem_insert.mpr (Or.inl (Prod.ext rfl hvb))
      rcases mem_insert.mp (show v ∈ insert x A from hv) with rfl | hv'
      · rw [add_comm u] at hsum
        have hub := (Nat.ModEq.add_left_cancel' _ hsum).eq_of_lt_of_lt
          (hlt _ hu) (hlt _ hb)
        exact mem_insert_of_mem (mem_insert.mpr (Or.inl (Prod.ext hub rfl)))
      exact mem_insert_of_mem (mem_insert_of_mem
        (mem_filter.mpr ⟨mem_product.mpr ⟨hu', hv'⟩, hsum⟩))
    · intro hp
      rcases mem_insert.mp hp with he | hp
      · rw [he]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self _ _, hb⟩, rfl⟩
      rcases mem_insert.mp hp with he | hp
      · rw [he]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, mem_insert_self _ _⟩,
          congrArg (· % m) (add_comm b x)⟩
      obtain ⟨huv, hsum⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_insert_of_mem (mem_product.mp huv).1, mem_insert_of_mem (mem_product.mp huv).2⟩, hsum⟩
  have hnot : (b, x) ∉ S := fun hp => hxA (mem_product.mp (mem_filter.mp hp).1).2
  unfold sigma
  rw [he]
  by_cases hbx : b = x
  · subst b
    rw [insert_idem, card_insert_of_notMem hnot, ite_eq_left rfl]
  · have hnot' : (x, b) ∉ insert (b, x) S := by
      intro hp
      rcases mem_insert.mp hp with he | hp
      · exact hbx (congrArg Prod.snd he)
      · exact hxA (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_insert_of_notMem hnot', card_insert_of_notMem hnot, ite_eq_right hbx]

theorem sigma_insert_away {x : ℕ} (hn : ∀ b ∈ insert x A, (x + b) % m ≠ n) :
    sigma m (insert x A) n = sigma m A n := by
  unfold sigma
  apply congrArg Finset.card
  ext ⟨u, v⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hu, hv⟩, he⟩
    rcases mem_insert.mp hu with rfl | huA
    · exact (hn _ hv he).elim
    rcases mem_insert.mp hv with rfl | hv
    · exact (hn u (mem_insert_of_mem huA) ((congrArg (· % m) (add_comm _ _)).trans he)).elim
    exact ⟨⟨huA, hv⟩, he⟩
  · exact fun ⟨⟨hu, hv⟩, he⟩ => ⟨⟨mem_insert_of_mem hu, mem_insert_of_mem hv⟩, he⟩

theorem IsBounded.insert_iff (h : IsBounded m r A) {x : ℕ} (hx : x < m) (hxA : x ∉ A) :
    IsBounded m r (insert x A) ↔
      ∀ b ∈ insert x A, sigma m A ((x + b) % m) + (if b = x then 1 else 2) ≤ r := by
  constructor
  · intro hi b hb
    rw [← sigma_insert_at h.1 hx hxA hb]
    exact (hi.2 _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hx))).2
  · intro hcap
    refine ⟨insert_subset (mem_range.mpr hx) h.1, fun n hn => ?_⟩
    by_cases hn' : ∃ b ∈ insert x A, (x + b) % m = n
    · obtain ⟨b, hb, rfl⟩ := hn'
      rw [sigma_insert_at h.1 hx hxA hb]
      exact ⟨(h.2 _ hn).1.trans (Nat.le_add_right _ _), hcap b hb⟩
    · rw [sigma_insert_away (fun b hb he => hn' ⟨b, hb, he⟩)]
      exact h.2 n hn

theorem extremalSets_different_card_of_insert {x : ℕ} (h : A ∈ extremalSets m)
    (hx : x < m) (hxA : x ∉ A) (hdiag : sigma m A ((x + x) % m) < ruzsaNumber m)
    (hcross : ∀ b ∈ A, sigma m A ((x + b) % m) + 2 ≤ ruzsaNumber m) :
    ∃ A₁ ∈ extremalSets m, ∃ A₂ ∈ extremalSets m, A₁.card ≠ A₂.card := by
  refine ⟨A, h, insert x A, (IsBounded.insert_iff h hx hxA).mpr ?_, ?_⟩
  · intro b hb
    split
    · rename_i he
      subst b
      exact hdiag
    · rename_i hne
      exact hcross b ((mem_insert.mp hb).resolve_left hne)
  · rw [card_insert_of_notMem hxA]
    omega

/-! ### Additive energy and a fourth-power bound for the parity bias -/

/-- Count ordered differences in the same system of representatives as the sums. -/
def delta (m : ℕ) (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => (p.1 + (m - p.2)) % m = n)).card

private theorem sum_sq_fiber (P : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (hf : ∀ p ∈ P, f p < m) :
    ∑ n ∈ range m, ((P.filter (fun p => f p = n)).card) ^ 2 =
      ((P ×ˢ P).filter (fun z => f z.1 = f z.2)).card := by
  let U := (P ×ˢ P).filter (fun z => f z.1 = f z.2)
  have hmap : Set.MapsTo (fun z => f z.1) (U : Set ((ℕ × ℕ) × (ℕ × ℕ))) (range m) :=
    fun _ hz => mem_range.mpr (hf _ (mem_product.mp (mem_filter.mp hz).1).1)
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun n _ => ?_
  rw [sq, ← card_product]
  apply congrArg Finset.card
  ext ⟨p, q⟩
  simp only [U, mem_product, mem_filter]
  grind

private theorem sums_eq_iff_differences_eq {a b c d : ℕ} (hb : b < m) (hd : d < m) :
    a + b ≡ c + d [MOD m] ↔ a + (m - d) ≡ c + (m - b) [MOD m] := by
  have h1 : a + (m - d) + (b + d) = a + b + m := by omega
  have h2 : c + (m - b) + (b + d) = c + d + m := by omega
  rw [← Nat.ModEq.add_iff_right (a := a + (m - d)) (b := c + (m - b))
    (Nat.ModEq.refl (n := m) (b + d)), h1, h2]
  exact (Nat.ModEq.add_iff_right (Nat.ModEq.refl (n := m) m)).symm

/-- Swapping the second entries of the two pairs sends equal sums to equal differences. -/
theorem sum_sigma_sq_eq_sum_delta_sq (hm : 0 < m) (hs : A ⊆ range m) :
    ∑ n ∈ range m, sigma m A n ^ 2 = ∑ n ∈ range m, delta m A n ^ 2 := by
  let P := A ×ˢ A
  let F (p : ℕ × ℕ) := (p.1 + p.2) % m
  let G (p : ℕ × ℕ) := (p.1 + (m - p.2)) % m
  let swap (z : (ℕ × ℕ) × (ℕ × ℕ)) := ((z.1.1, z.2.2), (z.2.1, z.1.2))
  unfold sigma delta
  rw [sum_sq_fiber P F (fun _ _ => Nat.mod_lt _ hm),
    sum_sq_fiber P G (fun _ _ => Nat.mod_lt _ hm)]
  refine card_bij' (fun z _ => swap z) (fun z _ => swap z) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨⟨a, b⟩, c, d⟩ hz
    simp only [P, F, G, swap, mem_filter, mem_product] at hz ⊢
    obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, he⟩ := hz
    exact ⟨⟨⟨ha, hd⟩, hc, hb⟩, (sums_eq_iff_differences_eq
      (mem_range.mp (hs hb)) (mem_range.mp (hs hd))).mp he⟩
  · rintro ⟨⟨a, b⟩, c, d⟩ hz
    simp only [P, F, G, swap, mem_filter, mem_product] at hz ⊢
    obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, he⟩ := hz
    exact ⟨⟨⟨ha, hd⟩, hc, hb⟩, (sums_eq_iff_differences_eq
      (mem_range.mp (hs hd)) (mem_range.mp (hs hb))).mpr he⟩

theorem delta_zero (hs : A ⊆ range m) : delta m A 0 = A.card := by
  unfold delta
  rw [← diag_card A]
  apply congrArg Finset.card
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_diag]
  constructor
  · rintro ⟨⟨ha, hb⟩, he⟩
    have hbt := mem_range.mp (hs hb)
    have he' : a + (m - b) ≡ b + (m - b) [MOD m] := by
      change (a + (m - b)) % m = (b + (m - b)) % m
      rw [Nat.add_sub_of_le hbt.le, Nat.mod_self, he]
    exact ⟨ha, (Nat.ModEq.add_right_cancel' _ he').eq_of_lt_of_lt (mem_range.mp (hs ha)) hbt⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, ha⟩, by rw [Nat.add_sub_of_le (mem_range.mp (hs ha)).le, Nat.mod_self]⟩

theorem sum_delta_even (hm : 0 < m) (hev : Even m) (hs : A ⊆ range m) :
    ∑ n ∈ (range m).filter Even, delta m A n =
      (A.filter Even).card ^ 2 + (A.filter (fun a => ¬Even a)).card ^ 2 := by
  unfold delta
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun p : ℕ × ℕ => (p.1 + (m - p.2)) % m),
    sq, sq, ← filter_product_card A A Even Even]
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  have hp' := mem_range.mp (hs (mem_product.mp hp).2)
  have hpar : Even (m - p.2) ↔ Even p.2 := by
    have := Nat.even_iff.mp hev
    rw [Nat.even_iff, Nat.even_iff]
    omega
  rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt _ hm), even_mod_iff hev,
    Nat.even_add, hpar, eq_iff_iff]

theorem sum_delta (hm : 0 < m) (A : Finset ℕ) :
    ∑ n ∈ range m, delta m A n = A.card ^ 2 := by
  rw [sq, ← card_product]
  exact (card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => (p.1 + (m - p.2)) % m)
    (s := A ×ˢ A) (t := range m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))).symm

theorem sum_delta_odd (hm : 0 < m) (hev : Even m) (hs : A ⊆ range m) :
    ∑ n ∈ (range m).filter (fun n => ¬Even n), delta m A n =
      2 * (A.filter Even).card * (A.filter (fun a => ¬Even a)).card := by
  have h := sum_filter_add_sum_filter_not (range m) Even (delta m A)
  rw [sum_delta_even hm hev hs, sum_delta hm, ← card_filter_add_card_filter_not (s := A) Even] at h
  nlinarith only [h]

/-- Separate the zero difference, then apply Cauchy–Schwarz on the two parity classes.
In expanded form the first three terms on the left, less 2Uk, are (U-k)² + V². -/
theorem parity_energy_lower (hm : 0 < m) (hev : Even m) (hs : A ⊆ range m) :
    let k := A.card
    let e := (A.filter Even).card
    let o := (A.filter (fun a => ¬Even a)).card
    let U := e ^ 2 + o ^ 2
    let V := 2 * e * o
    U ^ 2 + k ^ 2 + V ^ 2 + m / 2 * k ^ 2 ≤
      m / 2 * (∑ n ∈ range m, sigma m A n ^ 2) + 2 * U * k := by
  let E := (range m).filter Even
  let O := (range m).filter (fun n => ¬Even n)
  have hz : 0 ∈ E := mem_filter.mpr ⟨mem_range.mpr hm, ⟨0, rfl⟩⟩
  have hce : (∑ n ∈ E.erase 0, delta m A n) ^ 2 ≤
      m / 2 * ∑ n ∈ E.erase 0, delta m A n ^ 2 := by
    have hx := sq_sum_le_card_mul_sum_sq (s := E.erase 0) (f := delta m A)
    simp only [Nat.cast_id] at hx
    exact hx.trans (Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans
      (le_of_eq (card_range_even hev))))
  have hco : (∑ n ∈ O, delta m A n) ^ 2 ≤ m / 2 * ∑ n ∈ O, delta m A n ^ 2 := by
    have hx := sq_sum_le_card_mul_sum_sq (s := O) (f := delta m A)
    simpa only [O, Nat.cast_id, card_range_odd hev] using hx
  have hsum := sum_erase_add E (delta m A) hz
  rw [delta_zero hs, sum_delta_even hm hev hs] at hsum
  have hsq := sum_erase_add E (fun n => delta m A n ^ 2) hz
  rw [delta_zero hs] at hsq
  dsimp only
  rw [sum_sigma_sq_eq_sum_delta_sq hm hs,
    ← sum_filter_add_sum_filter_not (range m) Even (fun n => delta m A n ^ 2),
    ← hsq, ← hsum, ← sum_delta_odd hm hev hs]
  dsimp only [E, O] at hce hco ⊢
  linarith only [hce, hco]

/-- Swapping a pair partitions each non-diagonal fiber into two equally large parts. -/
theorem even_sigma_of_no_diagonal (h : ∀ a ∈ A, (a + a) % m ≠ n) : Even (sigma m A n) := by
  let P := (A ×ˢ A).filter (fun p => (p.1 + p.2) % m = n)
  have hs : ∀ p ∈ P, p.swap ∈ P := by
    intro p hp
    obtain ⟨huv, he⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, (congrArg (· % m) (add_comm _ _)).trans he⟩
  have hne : ∀ p ∈ P, p.1 ≠ p.2 := by
    intro p hp he
    have hsum := (mem_filter.mp hp).2
    rw [← he] at hsum
    exact h _ (mem_product.mp (mem_filter.mp hp).1).1 hsum
  let less (p : ℕ × ℕ) := p.1 < p.2
  have hc : (P.filter less).card = (P.filter (fun p => ¬ less p)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hp', hlt⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hs _ hp', not_lt_of_ge (le_of_lt hlt)⟩
    · intro p hp
      obtain ⟨hp', hlt⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hs _ hp', lt_of_le_of_ne (le_of_not_gt hlt) (hne _ hp').symm⟩
  refine ⟨(P.filter less).card, ?_⟩
  change P.card = _
  exact (card_filter_add_card_filter_not (s := P) less).symm.trans (congrArg (_ + ·) hc.symm)

/-- An even cap s and the next odd cap share this estimate: the exceptional values
1 and s+1 are only possible at doubles of elements of A. -/
theorem IsBounded.energy_upper (h : IsBounded m r A) (hm : 0 < m) {s : ℕ}
    (hs : 2 ≤ s) (hsev : Even s) (hr : r ≤ s + 1) :
    (∑ n ∈ range m, sigma m A n ^ 2) + 2 * s * m + A.card ≤
      (s + 2) * A.card ^ 2 + s * A.card := by
  let D := A.image (fun a => (a + a) % m)
  have hpt : ∀ n ∈ range m, sigma m A n ^ 2 + 2 * s ≤
      (s + 2) * sigma m A n + if n ∈ D then s - 1 else 0 := by
    intro n hn
    obtain ⟨hlo, hup⟩ := h.2 n (mem_range.mp hn)
    have hmax := hup.trans hr
    split
    · have hi : sigma m A n ^ 2 + s + 1 ≤ (s + 2) * sigma m A n := by
        nlinarith only [hlo, hmax]
      omega
    · rename_i hnot
      have hev := even_sigma_of_no_diagonal (A := A) (m := m) (n := n)
        (fun a ha he => hnot (mem_image.mpr ⟨a, ha, he⟩))
      have hlo' : 2 ≤ sigma m A n := by have := Nat.even_iff.mp hev; omega
      have hup' : sigma m A n ≤ s := by
        have := Nat.even_iff.mp hev
        have := Nat.even_iff.mp hsev
        omega
      nlinarith only [hlo', hup']
  have ht := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, sum_sigma hm A, ← sum_filter] at ht
  simp only [sum_const, smul_eq_mul, card_range] at ht
  have hd : ((range m).filter (· ∈ D)).card ≤ A.card :=
    (card_le_card (t := D) (fun _ hx => (mem_filter.mp hx).2)).trans card_image_le
  have ht' := ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (s - 1) hd) _)
  rw [mul_comm m (2 * s)] at ht'
  have hmul : A.card * (s - 1) + A.card = s * A.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ s by omega), mul_comm]
  omega

/-- Two integer supporting lines. Their constant terms add to 96, so over the two
equally large parity classes they cancel the 48m from four copies of the upper bound. -/
private theorem even_line (x : ℕ) : 34 * x ≤ 4 * x ^ 2 + 72 := by
  by_cases h : x ≤ 4
  · nlinarith [sq_nonneg (4 - (x : ℤ))]
  · nlinarith

private theorem odd_line (x : ℕ) : 20 * x ≤ 4 * x ^ 2 + 24 := by
  by_cases h : x ≤ 2
  · nlinarith [sq_nonneg (2 - (x : ℤ))]
  · nlinarith

theorem parity_energy_integer (hm : 0 < m) (hev : Even m) (hs : A ⊆ range m) :
    let k := A.card
    let e := (A.filter Even).card
    let o := (A.filter (fun a => ¬Even a)).card
    4 * k ^ 2 + 34 * (e ^ 2 + o ^ 2) + 20 * (2 * e * o) + 72 ≤
      4 * (∑ n ∈ range m, sigma m A n ^ 2) + 48 * m + 34 * k := by
  let E := (range m).filter Even
  let O := (range m).filter (fun n => ¬Even n)
  have hz : 0 ∈ E := mem_filter.mpr ⟨mem_range.mpr hm, ⟨0, rfl⟩⟩
  have hle := sum_le_sum (s := E.erase 0) (fun n _ => even_line (delta m A n))
  have hlo := sum_le_sum (s := O) (fun n _ => odd_line (delta m A n))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hle hlo
  have hcard : (E.erase 0).card + 1 = m / 2 := by
    rw [card_erase_add_one hz, card_range_even hev]
  have hsum := sum_erase_add E (delta m A) hz
  rw [delta_zero hs, sum_delta_even hm hev hs] at hsum
  have hsq := sum_erase_add E (fun n => delta m A n ^ 2) hz
  rw [delta_zero hs] at hsq
  have hcardO : O.card = m / 2 := card_range_odd hev
  have hhalf := Nat.mul_div_cancel' hev.two_dvd
  dsimp only
  rw [sum_sigma_sq_eq_sum_delta_sq hm hs,
    ← sum_filter_add_sum_filter_not (range m) Even (fun n => delta m A n ^ 2),
    ← hsq, ← hsum, ← sum_delta_odd hm hev hs]
  dsimp only [E, O] at hle hlo hcard hcardO ⊢
  omega

/-- For caps through seven, the integer energy certificate gives
7(e-o)² + 72 ≤ k² + 54k, without any assumption of extremality. -/
theorem IsBounded.parity_seven (h : IsBounded m r A)
    (hm : 0 < m) (hev : Even m) (hr : r ≤ 7) :
    let e := (A.filter Even).card
    let o := (A.filter (fun a => ¬Even a)).card
    7 * ((e : ℝ) - o) ^ 2 + 72 ≤ (A.card : ℝ) ^ 2 + 54 * A.card := by
  let e := (A.filter Even).card
  let o := (A.filter (fun a => ¬Even a)).card
  have hk : e + o = A.card := card_filter_add_card_filter_not Even
  have hupper := h.energy_upper hm (s := 6) (by decide) (by decide) hr
  have hlower := parity_energy_integer hm hev h.1
  have hnat : 7 * (e ^ 2 + o ^ 2) + 72 ≤ A.card ^ 2 + 54 * A.card + 14 * e * o := by
    change 4 * A.card ^ 2 + 34 * (e ^ 2 + o ^ 2) + 20 * (2 * e * o) + 72 ≤ _ at hlower
    linarith only [hlower, hupper, congrArg (· ^ 2) hk]
  have hreal : 7 * ((e : ℝ) ^ 2 + (o : ℝ) ^ 2) + 72 ≤
      (A.card : ℝ) ^ 2 + 54 * A.card + 14 * e * o := by exact_mod_cast hnat
  change 7 * ((e : ℝ) - o) ^ 2 + 72 ≤ _
  linarith only [hreal]

theorem IsBounded.evenProportion_seven (h : IsBounded m r A)
    (hm : 0 < m) (hev : Even m) (hr : r ≤ 7) :
    |evenProportion A - 1 / 2| ≤ Real.sqrt
      (((A.card : ℝ) ^ 2 + 54 * A.card - 72) / (28 * (A.card : ℝ) ^ 2)) := by
  let e := (A.filter Even).card
  let o := (A.filter (fun a => ¬Even a)).card
  have hk : e + o = A.card := card_filter_add_card_filter_not Even
  have hk' : 0 < (e : ℝ) + o := by
    exact_mod_cast (show 0 < e + o by rw [hk]; exact card_pos.mpr (h.nonempty hm))
  have hineq := h.parity_seven hm hev hr
  change 7 * ((e : ℝ) - o) ^ 2 + 72 ≤ _ at hineq
  unfold evenProportion
  rw [← hk, Nat.cast_add] at hineq ⊢
  apply Real.abs_le_sqrt
  change ((e : ℝ) / (e + (o : ℝ)) - 1 / 2) ^ 2 ≤ _
  field_simp
  linarith only [hineq]

/-! ### A universal lower bound and a witness criterion for exact values -/

private theorem integer_tangent (a x : ℕ) :
    (2 * a + 1) * x ≤ x ^ 2 + a * (a + 1) := by
  rcases le_or_gt x a with h | h
  · have h1 := Nat.mul_le_mul h (show x ≤ a + 1 by omega)
    nlinarith only [h, h1, sq_nonneg ((a : ℤ) - x)]
  · have h1 : a + 1 ≤ x := h
    nlinarith only [h1, sq_nonneg ((x : ℤ) - (a + 1))]

theorem energy_tangent (hm : 0 < m) (hs : A ⊆ range m) (a : ℕ) :
    A.card ^ 2 + (2 * a + 1) * A.card ^ 2 + a * (a + 1) ≤
      (∑ n ∈ range m, sigma m A n ^ 2) + m * (a * (a + 1)) + (2 * a + 1) * A.card := by
  have hz := mem_range.mpr hm
  have hsum := sum_erase_add (range m) (delta m A) hz
  rw [delta_zero hs, sum_delta hm] at hsum
  have hsq := sum_erase_add (range m) (fun n => delta m A n ^ 2) hz
  rw [delta_zero hs] at hsq
  have hcard := card_erase_add_one hz
  rw [card_range] at hcard
  have hline := sum_le_sum (s := (range m).erase 0) (fun n _ => integer_tangent a (delta m A n))
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hline
  rw [sum_sigma_sq_eq_sum_delta_sq hm hs, ← hsq]
  linarith only [hline, congrArg ((2 * a + 1) * ·) hsum,
    congrArg (· * (a * (a + 1))) hcard]

/-- The slopes 5 and 7 at nonzero differences imply m + 3 ≤ 4k and
k² + 6 ≤ 2m + 5k. Consequently k ≤ 12 and m ≤ 45. -/
theorem IsBounded.small_of_cap_five (h : IsBounded m r A) (hr : r ≤ 5) :
    A.card ≤ 12 ∧ m ≤ 45 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hA : A = ∅ := by simpa using h.1
    simp [hA]
  have hu := h.energy_upper hm (s := 4) (by decide) (by decide) hr
  have hl := energy_tangent hm h.1 2
  have hh := energy_tangent hm h.1 3
  have hm' : m + 3 ≤ 4 * A.card := by linarith only [hu, hl]
  have hk : A.card ^ 2 + 6 ≤ 2 * m + 5 * A.card := by linarith only [hu, hh]
  have hc : A.card ≤ 12 := by
    by_contra! hn
    nlinarith only [hm', hk, hn]
  exact ⟨hc, by omega⟩

theorem six_le_ruzsaNumber (hm : 46 ≤ m) : 6 ≤ ruzsaNumber m := by
  obtain ⟨A, hA⟩ := extremalSets_nonempty m
  by_contra! h
  have := (IsBounded.small_of_cap_five hA (by omega)).2
  omega

theorem extremal_of_six (hm : 46 ≤ m) (h : IsBounded m 6 A) :
    ruzsaNumber m = 6 ∧ A ∈ extremalSets m := by
  have he := le_antisymm h.ruzsaNumber_le (six_le_ruzsaNumber hm)
  exact ⟨he, by change IsBounded m (ruzsaNumber m) A; rwa [he]⟩

/-- The two common forms of the parity threshold agree over the reals. -/
theorem parity_threshold_eq : Real.sqrt (1 / 28) = 1 / (2 * Real.sqrt 7) := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (28 : ℝ) = 2 ^ 2 * 7 by norm_num,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- A uniform threshold for all bases of cap at most seven at even moduli. -/
theorem parity_uniform :
    ∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m →
      ∀ (r : ℕ) (A : Finset ℕ), IsBounded m r A → r ≤ 7 →
        |evenProportion A - 1 / 2| ≤ ε := by
  intro ε hε
  rw [← parity_threshold_eq] at hε
  have hε0 : 0 < ε := lt_of_le_of_lt (Real.sqrt_nonneg _) hε
  have hsq : 1 / 28 < ε ^ 2 := (Real.sqrt_lt' hε0).mp hε
  have hden : 0 < 28 * ε ^ 2 - 1 := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (54 / (28 * ε ^ 2 - 1))
  refine ⟨K ^ 2 + 1, ?_⟩
  intro m hm hev r A h hr
  have hm' : 0 < m := by omega
  have hk : K < A.card := by
    by_contra! hn
    have hh := (h.card_bounds.1.trans (Nat.pow_le_pow_left hn 2))
    omega
  have hk' : 0 < (A.card : ℝ) := by exact_mod_cast (card_pos.mpr (h.nonempty hm'))
  have hlin := (div_lt_iff₀ hden).mp (hK.trans (show (K : ℝ) < A.card by exact_mod_cast hk))
  refine (h.evenProportion_seven hm' hev hr).trans ((Real.sqrt_le_left hε0.le).mpr ?_)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_lt_mul_of_pos_left hlin hk']

/-- Restricted uniform version of the parity question. For every threshold above
1 / √28 the inequality holds eventually at all even moduli with Ruzsa number at most seven. -/
theorem extremalSets_even_proportion_cap_seven :
    ∀ ε : ℝ, Real.sqrt (1 / 28) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m → ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε := by
  intro ε hε
  rw [parity_threshold_eq] at hε
  obtain ⟨M, hM⟩ := parity_uniform ε hε
  exact ⟨M, fun m hm hev hr A hA => hM m hm hev _ A hA hr⟩

/-- The quantitative gap estimate implies the uniform conclusion above the half threshold. -/
theorem extremalSets_largestGap_above_half :
    ∀ ε : ℝ, 1 / 2 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ A ∈ extremalSets m,
      (largestGap m A : ℝ) / m ≤ ε := by
  intro ε hε
  have hden : 0 < 2 * ε - 1 := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * ε - 1))
  refine ⟨K + 1, ?_⟩
  intro m hm A hA
  have hm' : 0 < m := by omega
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm'
  have hKm : (K : ℝ) < m := by exact_mod_cast (show K < m from hm)
  have hlin := (div_lt_iff₀ hden).mp (hK.trans hKm)
  refine (IsBounded.gap_ratio hA hm').trans ?_
  field_simp
  linarith only [hlin]

/-- A continuous version valid for any even cap s or s+1. It keeps the modulus
and both parity counts, so a candidate can be rejected before enumerating sets. -/
theorem IsBounded.parity_energy_window (h : IsBounded m r A) (hm : 0 < m)
    (hev : Even m) {s : ℕ} (hs : 2 ≤ s) (hsev : Even s) (hr : r ≤ s + 1) :
    let k := (A.card : ℝ)
    let e := ((A.filter Even).card : ℝ)
    let o := ((A.filter (fun a => ¬Even a)).card : ℝ)
    (k ^ 2 - k) ^ 2 + ((e - o) ^ 2 - k) ^ 2 + 2 * s * (m : ℝ) ^ 2 ≤
      m * (((s : ℝ) + 1) * k ^ 2 + (s - 1) * k) := by
  let X := ∑ n ∈ range m, sigma m A n ^ 2
  let k := A.card
  let e := (A.filter Even).card
  let o := (A.filter (fun a => ¬Even a)).card
  have hk : e + o = k := card_filter_add_card_filter_not Even
  have hlow := parity_energy_lower hm hev h.1
  have hu := h.energy_upper hm hs hsev hr
  have hp : 2 * ((e ^ 2 + o ^ 2) ^ 2 + k ^ 2 + (2 * e * o) ^ 2) + m * k ^ 2 ≤
      m * X + 4 * (e ^ 2 + o ^ 2) * k := by
    have hh := Nat.mul_div_cancel' hev.two_dvd
    change (e ^ 2 + o ^ 2) ^ 2 + k ^ 2 + (2 * e * o) ^ 2 + m / 2 * k ^ 2 ≤
      m / 2 * X + 2 * (e ^ 2 + o ^ 2) * k at hlow
    linarith only [hlow, congrArg (· * k ^ 2) hh, congrArg (· * X) hh]
  have hq : 2 * (((e : ℝ) ^ 2 + (o : ℝ) ^ 2) ^ 2 + (k : ℝ) ^ 2 + (2 * (e : ℝ) * o) ^ 2) +
      m * (k : ℝ) ^ 2 ≤ (m : ℝ) * X + 4 * ((e : ℝ) ^ 2 + (o : ℝ) ^ 2) * k := by
    exact_mod_cast hp
  have hv : (X : ℝ) + 2 * s * (m : ℝ) + k ≤ ((s : ℝ) + 2) * (k : ℝ) ^ 2 + (s : ℝ) * k := by
    exact_mod_cast hu
  have hi : ((k : ℝ) ^ 2 - k) ^ 2 + (((e : ℝ) - o) ^ 2 - k) ^ 2 =
      2 * (((e : ℝ) ^ 2 + (o : ℝ) ^ 2) ^ 2 + (k : ℝ) ^ 2 + (2 * (e : ℝ) * o) ^ 2) -
        4 * ((e : ℝ) ^ 2 + (o : ℝ) ^ 2) * k := by
    rw [← hk, Nat.cast_add]
    ring
  change ((k : ℝ) ^ 2 - k) ^ 2 + (((e : ℝ) - o) ^ 2 - k) ^ 2 + 2 * s * (m : ℝ) ^ 2 ≤
    m * (((s : ℝ) + 1) * (k : ℝ) ^ 2 + (s - 1) * (k : ℝ))
  linarith only [hi, hq, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)]

/-! ### Window energy and cyclic gaps under a cap of seven -/

/-- The two neighboring integer slopes constrain the density on both sides. -/
theorem IsBounded.card_window_seven (h : IsBounded m r A) (hm : 0 < m) (hr : r ≤ 7) :
    3 * m + 3 ≤ A.card ^ 2 + 5 * A.card ∧ A.card ^ 2 + 10 ≤ 4 * m + 7 * A.card := by
  have hu := h.energy_upper hm (s := 6) (by decide) (by decide) hr
  constructor
  · linarith only [hu, energy_tangent hm h.1 2]
  · linarith only [hu, energy_tangent hm h.1 4]

private theorem excess_line (x : ℕ) :
    2 * (x - 4) + 7 * x ≤ x ^ 2 + 12 := by
  rcases le_or_gt x 4 with hx | hx
  · have := integer_tangent 3 x
    omega
  · have := integer_tangent 4 x
    omega

/-- The total excess of the nonzero difference counts over four is at most 6k−6. -/
theorem IsBounded.delta_excess (h : IsBounded m r A) (hm : 0 < m) (hr : r ≤ 7) :
    (∑ t ∈ (range m).erase 0, (delta m A t - 4)) + 6 ≤ 6 * A.card := by
  have hu := h.energy_upper hm (s := 6) (by decide) (by decide) hr
  rw [sum_sigma_sq_eq_sum_delta_sq hm h.1] at hu
  have hz := mem_range.mpr hm
  have hc := card_erase_add_one hz
  rw [card_range] at hc
  have hsum := sum_erase_add (range m) (delta m A) hz
  rw [delta_zero h.1, sum_delta hm] at hsum
  have hsq := sum_erase_add (range m) (fun n => delta m A n ^ 2) hz
  rw [delta_zero h.1] at hsq
  have hl := sum_le_sum (s := (range m).erase 0) (fun n _ => excess_line (delta m A n))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hl
  omega

theorem delta_le_card (hs : A ⊆ range m) (n : ℕ) : delta m A n ≤ A.card := by
  unfold delta
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq (he : b = d)
    subst d
    obtain ⟨hab, hap⟩ := mem_filter.mp hp
    obtain ⟨hcb, hcp⟩ := mem_filter.mp hq
    have hmod : a + (m - b) ≡ c + (m - b) [MOD m] := hap.trans hcp.symm
    have hac := (Nat.ModEq.add_right_cancel' _ hmod).eq_of_lt_of_lt
      (mem_range.mp (hs (mem_product.mp hab).1)) (mem_range.mp (hs (mem_product.mp hcb).1))
    exact Prod.ext hac rfl

/-- Rearrange a+b=c+d as a−c=d−b, then count by the common difference. -/
theorem mixed_energy_eq (hm : 0 < m) (hs : A ⊆ range m) {B : Finset ℕ} (ht : B ⊆ range m) :
    (∑ n ∈ range m, ((A ×ˢ B).filter fun p => (p.1 + p.2) % m = n).card ^ 2) =
      ∑ t ∈ range m, delta m A t * delta m B t := by
  let P := A ×ˢ B
  let F (p : ℕ × ℕ) := (p.1 + p.2) % m
  let D (p : ℕ × ℕ) := (p.1 + (m - p.2)) % m
  let U := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun z => D z.1 = D z.2
  have he : ((P ×ˢ P).filter fun z => F z.1 = F z.2).card = U.card := by
    refine card_bij' (fun z _ => ((z.1.1, z.2.1), (z.2.2, z.1.2)))
      (fun z _ => ((z.1.1, z.2.2), (z.1.2, z.2.1))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨⟨a, b⟩, c, d⟩ hz
      simp only [P, U, F, D, mem_filter, mem_product] at hz ⊢
      obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, heq⟩ := hz
      rw [add_comm c d] at heq
      exact ⟨⟨⟨ha, hc⟩, hd, hb⟩, (sums_eq_iff_differences_eq
        (mem_range.mp (ht hb)) (mem_range.mp (hs hc))).mp heq⟩
    · rintro ⟨⟨a, c⟩, d, b⟩ hz
      simp only [P, U, F, D, mem_filter, mem_product] at hz ⊢
      obtain ⟨⟨⟨ha, hc⟩, hd, hb⟩, heq⟩ := hz
      rw [add_comm c d]
      exact ⟨⟨⟨ha, hb⟩, hc, hd⟩, (sums_eq_iff_differences_eq
        (mem_range.mp (ht hb)) (mem_range.mp (hs hc))).mpr heq⟩
  have hmap : Set.MapsTo (fun z => D z.1) (U : Set ((ℕ × ℕ) × (ℕ × ℕ))) (range m) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
  rw [sum_sq_fiber P F (fun _ _ => Nat.mod_lt _ hm), he, card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun t _ => ?_
  unfold delta
  rw [← card_product]
  apply congrArg Finset.card
  ext ⟨p, q⟩
  simp only [U, D, mem_product, mem_filter]
  grind

/-- The diagonal contributes k|B|. Off the diagonal each excess unit is weighted
by at most |B|, and the remaining weight has total |B|²−|B|. -/
theorem IsBounded.mixed_energy_le (h : IsBounded m r A) (hm : 0 < m) (hr : r ≤ 7)
    {B : Finset ℕ} (ht : B ⊆ range m) :
    ∑ t ∈ range m, delta m A t * delta m B t ≤
      B.card * (4 * B.card + 7 * A.card - 10) := by
  have hz := mem_range.mpr hm
  have hsum := sum_erase_add (range m) (delta m B) hz
  rw [delta_zero ht, sum_delta hm] at hsum
  have hpt : ∀ t ∈ (range m).erase 0,
      delta m A t * delta m B t ≤ 4 * delta m B t + (delta m A t - 4) * B.card := by
    intro t _
    calc
      _ ≤ (4 + (delta m A t - 4)) * delta m B t :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (delta_le_card ht t)) _
  have hle := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at hle
  have hex := Nat.mul_le_mul_right B.card (h.delta_excess hm hr)
  rw [← sum_erase_add (range m) _ hz, delta_zero h.1, delta_zero ht, Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  linarith only [hle, hex, hsum]

/-- Add an interval of length h to A. Starting at an element just before a
largest gap, every possible sum is at forward distance in [G,m+h). -/
theorem IsBounded.interval_support (h : IsBounded m r A) (hm : 0 < m) (w : ℕ) :
    ((A ×ˢ range w).image (fun p => (p.1 + p.2) % m)).card ≤ m - largestGap m A + w := by
  obtain ⟨a, ha, hga⟩ := exists_mem_eq_sup A (h.nonempty hm) (gap m A)
  change largestGap m A = gap m A a at hga
  let G := largestGap m A
  let S := (range (m - G + w)).image fun i => (a + (G + i)) % m
  have hs : (A ×ˢ range w).image (fun p => (p.1 + p.2) % m) ⊆ S := by
    intro x hx
    obtain ⟨⟨b, i⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hb, hi⟩ := mem_product.mp hp
    change b ∈ A at hb
    have hi' : i < w := mem_range.mp hi
    obtain ⟨hmin, hmax, he⟩ := h.step_bounds ha hb
    have hG : G ≤ step m a b := hga.le.trans hmin
    refine mem_image.mpr ⟨step m a b + i - G, mem_range.mpr (by omega), ?_⟩
    change (a + (G + (step m a b + i - G))) % m = (b + i) % m
    rw [show a + (G + (step m a b + i - G)) = a + step m a b + i by omega]
    exact he.add_right i
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

/-- Cauchy–Schwarz on the support of the mixed sum counts. -/
theorem mixed_support_energy (hm : 0 < m) (hs : A ⊆ range m) {B : Finset ℕ}
    (ht : B ⊆ range m) :
    (A.card * B.card) ^ 2 ≤ ((A ×ˢ B).image (fun p => (p.1 + p.2) % m)).card *
      ∑ t ∈ range m, delta m A t * delta m B t := by
  let P := A ×ˢ B
  let F (p : ℕ × ℕ) := (p.1 + p.2) % m
  let S := P.image F
  let f (n : ℕ) := (P.filter fun p => F p = n).card
  have hmap : Set.MapsTo F (P : Set (ℕ × ℕ)) S := fun _ hp => mem_image_of_mem F hp
  have hsub : S ⊆ range m := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hm)
  have hsum : ∑ n ∈ S, f n = A.card * B.card :=
    (card_eq_sum_card_fiberwise hmap).symm.trans (card_product A B)
  have hc := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
  rw [hsum, Nat.cast_id] at hc
  rw [← mixed_energy_eq hm hs ht]
  exact hc.trans (Nat.mul_le_mul_left S.card (sum_le_sum_of_subset (f := fun n => f n ^ 2) hsub))

/-- The gap inequality holds up to cap seven, and for every positive window
length at most m, even if it is longer than the largest gap. -/
theorem IsBounded.gap_window (h : IsBounded m r A) (hr : r ≤ 7)
    {w : ℕ} (hw : 0 < w) (hwm : w ≤ m) :
    A.card ^ 2 * w ≤ (m - largestGap m A + w) * (4 * w + 7 * A.card - 10) := by
  have hm := hw.trans_le hwm
  have ht := range_mono hwm
  have hc := (mixed_support_energy hm h.1 ht).trans
    (Nat.mul_le_mul (h.interval_support hm w) (h.mixed_energy_le hm hr ht))
  rw [card_range] at hc
  apply Nat.le_of_mul_le_mul_right _ hw
  convert hc using 1 <;> ring

/-- The specified form for six-bounded bases. -/
theorem IsBounded.gap_window_six (h : IsBounded m 6 A) {w : ℕ}
    (hw : 1 ≤ w) (hwG : w ≤ largestGap m A) :
    A.card ^ 2 * w ≤ (m - largestGap m A + w) * (4 * w + 7 * A.card - 10) := by
  have := h.largestGap_bound
  exact h.gap_window (by decide) hw (by omega)

/-- A window of length tk gives a purely integral error estimate, with free t. -/
theorem IsBounded.gap_scaled (h : IsBounded m r A) (hm : 0 < m) (hr : r ≤ 7)
    {t : ℕ} (ht : 0 < t) :
    4 * t * largestGap m A ≤ (t + 7) * m + (4 * t + 5) * t * A.card := by
  let k := A.card
  let G := largestGap m A
  change 4 * t * G ≤ (t + 7) * m + (4 * t + 5) * t * k
  have hk : 0 < k := card_pos.mpr (h.nonempty hm)
  have hG : G ≤ m := by
    have hb : 2 * G ≤ m + 1 := h.largestGap_bound
    omega
  rcases le_or_gt G (t * k) with hg | hg
  · linarith only [Nat.mul_le_mul_left (4 * t) hg, Nat.zero_le ((t + 7) * m),
      Nat.zero_le (t * k)]
  have hw : 0 < t * k := Nat.mul_pos ht hk
  have hc : k ^ 2 * t ≤ (m - G + t * k) * (4 * t + 7) := by
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      _ = k ^ 2 * (t * k) := by rw [mul_assoc]
      _ ≤ (m - G + t * k) * (4 * (t * k) + 7 * k - 10) :=
        h.gap_window hr hw (hg.le.trans hG)
      _ ≤ (m - G + t * k) * (4 * (t * k) + 7 * k) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
  have hd : 3 * m + 3 ≤ k ^ 2 + 5 * k := (h.card_window_seven hm hr).1
  have hdiff : (m - G + t * k) + G = m + t * k := by omega
  have hle : m - G + t * k ≤ m := by omega
  linarith only [hc, Nat.mul_le_mul_right t hd, congrArg (t * ·) hdiff, hle, Nat.zero_le t]

/-- For large enough moduli, absorb the linear-in-k error into one copy of m. -/
theorem IsBounded.gap_quarter_estimate (h : IsBounded m r A) (hr : r ≤ 7)
    {t : ℕ} (ht : 0 < t) (hm : (7 * ((4 * t + 5) * t)) ^ 2 + 1 ≤ m) :
    4 * t * largestGap m A ≤ (t + 8) * m := by
  have hm0 : 0 < m := by omega
  have hk : 7 * ((4 * t + 5) * t) ≤ A.card := by
    by_contra! hn
    have hle := h.card_bounds.1.trans (Nat.pow_le_pow_left hn.le 2)
    omega
  have herror : (4 * t + 5) * t * A.card ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 7 by decide)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right A.card hk).trans
      ((le_of_eq (sq A.card).symm).trans (h.card_bounds.2.trans (Nat.mul_le_mul_right _ hr)))
  linarith only [h.gap_scaled hm0 hr ht, herror]

/-- Uniform over all bases of cap at most seven, independently of extremality. -/
theorem gap_quarter_uniform :
    ∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ (r : ℕ) (A : Finset ℕ),
      IsBounded m r A → r ≤ 7 → (largestGap m A : ℝ) / m ≤ ε := by
  intro ε hε
  have hden : 0 < 4 * ε - 1 := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt (8 / (4 * ε - 1))
  have ht' : 0 < (t : ℝ) := (by positivity : 0 < 8 / (4 * ε - 1)).trans ht
  have htn : 0 < t := by exact_mod_cast ht'
  have hcoef : (t : ℝ) + 8 ≤ 4 * t * ε := by
    linarith only [(div_lt_iff₀ hden).mp ht]
  refine ⟨(7 * ((4 * t + 5) * t)) ^ 2 + 1, ?_⟩
  intro m hm r A h hr
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hle : 4 * (t : ℝ) * largestGap m A ≤ (t + 8 : ℝ) * m := by
    exact_mod_cast h.gap_quarter_estimate hr htn hm
  apply (div_le_iff₀ hm').mpr
  apply le_of_mul_le_mul_left _ (show 0 < (4 : ℝ) * t by positivity)
  rw [← mul_assoc]
  exact hle.trans (mul_le_mul_of_nonneg_right hcoef hm'.le)

theorem extremalSets_largestGap_cap_seven :
    ∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, (largestGap m A : ℝ) / m ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := gap_quarter_uniform ε hε
  exact ⟨M, fun m hm hr A hA => hM m hm _ A hA hr⟩

theorem extremalSets_parity_cap_seven :
    ∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m → ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε := by
  rw [← parity_threshold_eq]
  exact extremalSets_even_proportion_cap_seven

/-- With an eventual cap, both thresholds hold uniformly on all sufficiently
large moduli. The cap hypothesis is separate from either conclusion. -/
theorem extremalSets_thresholds_of_eventually_seven
    (hR : ∃ M₀ : ℕ, ∀ m ≥ M₀, ruzsaNumber m ≤ 7) :
    (∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ A ∈ extremalSets m,
      (largestGap m A : ℝ) / m ≤ ε) ∧
    (∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m →
      ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε) := by
  obtain ⟨M₀, h₀⟩ := hR
  constructor
  · intro ε hε
    obtain ⟨M, hM⟩ := extremalSets_largestGap_cap_seven ε hε
    exact ⟨max M M₀, fun m hm => hM m (le_of_max_le_left hm) (h₀ m (le_of_max_le_right hm))⟩
  · intro ε hε
    obtain ⟨M, hM⟩ := extremalSets_parity_cap_seven ε hε
    exact ⟨max M M₀, fun m hm hev =>
      hM m (le_of_max_le_left hm) hev (h₀ m (le_of_max_le_right hm))⟩

/-! ### Exact certificates by packing the representation counts in base 32 -/

private def listTotal (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a + listTotal f l

private theorem listTotal_eq_sum (f : ℕ → ℕ) (l : List ℕ) (hl : l.Nodup) :
    listTotal f l = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp [listTotal]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    simp [listTotal, ha, ih hl]

/-- One unit in digit n for each ordered pair with residue n. -/
private def packedSums (m : ℕ) (l : List ℕ) : ℕ :=
  listTotal (fun a => listTotal (fun b => 32 ^ ((a + b) % m)) l) l

private theorem packedSums_eq (hm : 0 < m) (l : List ℕ) (hl : l.Nodup) :
    packedSums m l = ∑ n ∈ range m, sigma m l.toFinset n * 32 ^ n := by
  let P := l.toFinset ×ˢ l.toFinset
  let F := fun p : ℕ × ℕ => (p.1 + p.2) % m
  have hmap : ∀ p ∈ P, F p ∈ range m := fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
  calc
    packedSums m l = ∑ p ∈ P, 32 ^ F p := by
      rw [sum_product]
      simp only [packedSums, listTotal_eq_sum _ l hl, F]
    _ = ∑ n ∈ range m, ∑ p ∈ P with F p = n, 32 ^ F p :=
      (sum_fiberwise_of_maps_to hmap (fun p => 32 ^ F p)).symm
    _ = _ := by
      refine sum_congr rfl fun n _ => ?_
      calc
        _ = ∑ _p ∈ P with F _p = n, 32 ^ n :=
          sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
        _ = _ := by rw [sum_const, smul_eq_mul]; rfl

private def digitsValid : ℕ → ℕ → Bool
  | 0, _ => true
  | m + 1, s => decide (1 ≤ s % 32 ∧ s % 32 ≤ 6) && digitsValid m (s / 32)

/-- The digit test is sound whenever all coefficients are strictly below the base. -/
private theorem digitsValid_sound (m : ℕ) (f : ℕ → ℕ) (hf : ∀ n < m, f n < 32)
    (h : digitsValid m (∑ n ∈ range m, f n * 32 ^ n) = true) :
    ∀ n < m, 1 ≤ f n ∧ f n ≤ 6 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have he : (∑ n ∈ range (m + 1), f n * 32 ^ n) =
        f 0 + 32 * ∑ n ∈ range m, f (n + 1) * 32 ^ n := by
      rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [pow_succ]
      ring
    have h0 := hf 0 (by omega)
    rw [he, digitsValid, Bool.and_eq_true, decide_eq_true_eq,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt h0, zero_add] at h
    rintro (_ | n) hn
    · exact h.1
    · exact ih (fun i => f (i + 1)) (fun i hi => hf _ (by omega)) h.2 n (by omega)

/-- The list itself is the certificate. The bound on the size rules out carries
since a fixed residue has at most one partner per first coordinate. -/
private theorem certified_six (m : ℕ) (l : List ℕ) (hm : 46 ≤ m) (hl : l.Nodup)
    (hlt : l.length < 32) (hmem : l.all (fun a => decide (a < m)) = true)
    (hcheck : digitsValid m (packedSums m l) = true) :
    ruzsaNumber m = 6 ∧ ∃ A ∈ extremalSets m, A.card = l.length := by
  have hs : l.toFinset ⊆ range m := by
    intro a ha
    exact mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp hmem a (List.mem_toFinset.mp ha)))
  have hcard := List.toFinset_card_of_nodup hl
  have hsmall : ∀ n < m, sigma m l.toFinset n < 32 :=
    fun n _ => (sigma_le_card hs n).trans_lt (hcard.trans_lt hlt)
  rw [packedSums_eq (by omega) l hl] at hcheck
  obtain ⟨hR, hE⟩ := extremal_of_six hm ⟨hs, digitsValid_sound m _ hsmall hcheck⟩
  exact ⟨hR, l.toFinset, hE, hcard⟩

theorem ruzsa_103_size_18 :
    ruzsaNumber 103 = 6 ∧ ∃ A ∈ extremalSets 103, A.card = 18 := by
  exact certified_six 103
    [0, 1, 8, 9, 13, 14, 23, 30, 34, 61, 64, 66, 72, 76, 79, 81, 93, 100]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_103_size_19 :
    ruzsaNumber 103 = 6 ∧ ∃ A ∈ extremalSets 103, A.card = 19 := by
  exact certified_six 103
    [3, 7, 14, 33, 37, 49, 50, 51, 55, 57, 66, 70, 71, 78, 79, 81, 82, 97, 100]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_103_two_sizes :
    ruzsaNumber 103 = 6 ∧ ∃ A₁ ∈ extremalSets 103, ∃ A₂ ∈ extremalSets 103,
      A₁.card = 18 ∧ A₂.card = 19 := by
  obtain ⟨hR, A₁, h₁, hc₁⟩ := ruzsa_103_size_18
  obtain ⟨_, A₂, h₂, hc₂⟩ := ruzsa_103_size_19
  exact ⟨hR, A₁, h₁, A₂, h₂, hc₁, hc₂⟩

theorem ruzsa_133_size_21 :
    ruzsaNumber 133 = 6 ∧ ∃ A ∈ extremalSets 133, A.card = 21 := by
  exact certified_six 133
    [1, 8, 11, 14, 19, 21, 35, 37, 38, 46, 58, 76, 88, 98, 102, 106, 107, 112, 113, 119, 121]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_133_size_22 :
    ruzsaNumber 133 = 6 ∧ ∃ A ∈ extremalSets 133, A.card = 22 := by
  exact certified_six 133
    [0, 1, 4, 5, 16, 19, 20, 25, 38, 54, 64, 66, 76, 80, 83, 93, 100, 101, 106, 123, 125, 131]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_133_two_sizes :
    ruzsaNumber 133 = 6 ∧ ∃ A₁ ∈ extremalSets 133, ∃ A₂ ∈ extremalSets 133,
      A₁.card = 21 ∧ A₂.card = 22 := by
  obtain ⟨hR, A₁, h₁, hc₁⟩ := ruzsa_133_size_21
  obtain ⟨_, A₂, h₂, hc₂⟩ := ruzsa_133_size_22
  exact ⟨hR, A₁, h₁, A₂, h₂, hc₁, hc₂⟩

theorem ruzsa_101_size_19 :
    ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 19 := by
  exact certified_six 101
    [3, 6, 14, 21, 24, 32, 33, 37, 38, 40, 44, 46, 57, 58, 62, 65, 79, 94, 95]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_102_size_19 :
    ruzsaNumber 102 = 6 ∧ ∃ A ∈ extremalSets 102, A.card = 19 := by
  exact certified_six 102
    [1, 6, 14, 15, 24, 26, 31, 33, 37, 38, 43, 63, 64, 79, 81, 82, 93, 97, 100]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_104_size_19 :
    ruzsaNumber 104 = 6 ∧ ∃ A ∈ extremalSets 104, A.card = 19 := by
  exact certified_six 104
    [14, 15, 22, 25, 28, 42, 54, 60, 65, 68, 75, 77, 81, 84, 85, 86, 90, 91, 99]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_105_size_19 :
    ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 19 := by
  exact certified_six 105
    [19, 21, 23, 27, 28, 39, 41, 42, 46, 54, 57, 66, 67, 74, 79, 83, 88, 96, 98]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_107_size_19 :
    ruzsaNumber 107 = 6 ∧ ∃ A ∈ extremalSets 107, A.card = 19 := by
  exact certified_six 107
    [6, 20, 22, 23, 25, 32, 33, 36, 37, 43, 48, 67, 70, 72, 91, 92, 98, 100, 104]
    (by decide) (by decide) (by decide) rfl rfl

theorem ruzsa_127_size_22 :
    ruzsaNumber 127 = 6 ∧ ∃ A ∈ extremalSets 127, A.card = 22 := by
  exact certified_six 127
    [0, 1, 3, 4, 12, 14, 17, 19, 32, 41, 47, 53, 57, 67, 69, 76, 83, 100, 101, 107, 118, 122]
    (by decide) (by decide) (by decide) rfl rfl


open Finset
variable {m r w : ℕ} {A : Finset ℕ}

/-! ### Lower difference counts and correlations of translated windows -/

private theorem deficit_line (x : ℕ) :
    2 * (3 - x) + 7 * x ≤ x ^ 2 + 12 := by
  by_cases h : x ≤ 3
  · have : 5 * x ≤ x ^ 2 + 6 := by
      rcases le_or_gt x 2 with h' | h'
      · nlinarith [sq_nonneg ((x : ℤ) - 2)]
      · nlinarith
    omega
  · have : 7 * x ≤ x ^ 2 + 12 := by nlinarith
    omega

theorem IsBounded.delta_deficit (h : IsBounded m r A) (hm : 0 < m) (hr : r ≤ 7) :
    (∑ t ∈ range m, (3 - delta m A t)) ≤ 6 * A.card := by
  have hu := h.energy_upper hm (s := 6) (by decide) (by decide) hr
  rw [sum_sigma_sq_eq_sum_delta_sq hm h.1] at hu
  have hz := mem_range.mpr hm
  have hc := card_erase_add_one hz
  rw [card_range] at hc
  have hsum := sum_erase_add (range m) (delta m A) hz
  rw [delta_zero h.1, sum_delta hm] at hsum
  have hsq := sum_erase_add (range m) (fun n => delta m A n ^ 2) hz
  rw [delta_zero h.1] at hsq
  have hl := sum_le_sum (s := (range m).erase 0) (fun n _ => deficit_line (delta m A n))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hl
  rw [← sum_erase_add (range m) _ hz, delta_zero h.1]
  omega

namespace Window
def value (m : ℕ) (A : Finset ℕ) (w x : ℕ) : ℕ :=
  ((A ×ˢ range w).filter fun z => (z.1 + z.2) % m = x % m).card

theorem rotate (hm : 0 < m) (g : ℕ → ℕ) (d : ℕ) :
    (∑ n ∈ range m, g ((n + d) % m)) = ∑ n ∈ range m, g n := by
  let e := m - d % m
  have he : d + e ≡ 0 [MOD m] := by
    have hh := (Nat.mod_modEq d m).symm.add_right e
    rw [show d % m + e = m from Nat.add_sub_of_le (Nat.mod_lt _ hm).le] at hh
    exact hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  refine sum_nbij' (fun x => (x + d) % m) (fun x => (x + e) % m)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
    ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [Nat.mod_add_mod, add_assoc]
    exact Eq.trans (he.add_left x) (Nat.mod_eq_of_lt (mem_range.mp hx))
  · intro x hx
    rw [Nat.mod_add_mod, add_assoc, add_comm e d]
    exact Eq.trans (he.add_left x) (Nat.mod_eq_of_lt (mem_range.mp hx))

theorem mass (hm : 0 < m) (A : Finset ℕ) (w s : ℕ) :
    ∑ n ∈ range m, value m A w (n + s) = A.card * w := by
  let P := A ×ˢ range w
  let F (z : ℕ × ℕ) := (z.1 + z.2) % m
  have hmap : Set.MapsTo F (P : Set (ℕ × ℕ)) (range m) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
  have hh := card_eq_sum_card_fiberwise hmap
  unfold value
  rw [rotate hm (fun n => (P.filter fun z => F z = n).card) s, ← hh,
    card_product, card_range]

theorem norm (h : IsBounded m r A) (hm : 0 < m) (hr : r ≤ 7) (hw : w ≤ m) (s : ℕ) :
    ∑ n ∈ range m, value m A w (n + s) ^ 2 ≤ 4 * w ^ 2 + 7 * A.card * w := by
  let g (n : ℕ) := ((A ×ˢ range w).filter fun z => (z.1 + z.2) % m = n).card ^ 2
  change ∑ n ∈ range m, g ((n + s) % m) ≤ _
  rw [rotate hm]
  unfold g
  rw [mixed_energy_eq hm h.1 (range_mono hw)]
  have hb := h.mixed_energy_le hm hr (range_mono hw)
  rw [card_range] at hb
  exact hb.trans ((Nat.mul_le_mul_left w (Nat.sub_le _ _)).trans (by ring_nf; exact le_rfl))

private theorem shift_diff {a b i j d : ℕ} (ha : a < m) (hj : j < m) :
    a + i + d ≡ b + j [MOD m] ↔ b + (m - a) ≡ i + d + (m - j) [MOD m] := by
  rw [← Nat.ModEq.add_iff_right (a := b + (m - a)) (b := i + d + (m - j))
    (Nat.ModEq.refl (n := m) (a + j)),
    show b + (m - a) + (a + j) = b + j + m by omega,
    show i + d + (m - j) + (a + j) = a + i + d + m by omega,
    Nat.ModEq.add_iff_right (Nat.ModEq.refl (n := m) m)]
  exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

private def shifted (m w d n : ℕ) : ℕ :=
  ((range w ×ˢ range w).filter fun z => (z.1 + d + (m - z.2)) % m = n).card

private theorem corr_eq (hm : 0 < m) (hA : A ⊆ range m) (hw : w ≤ m) (d : ℕ) :
    (∑ n ∈ range m, value m A w n * value m A w (n + d)) =
      ∑ t ∈ range m, delta m A t * shifted m w d t := by
  let P := A ×ˢ range w
  let F (z : ℕ × ℕ) := (z.1 + z.2) % m
  let D (z : ℕ × ℕ) := (z.1 + (m - z.2)) % m
  let V (z : ℕ × ℕ) := (z.1 + d + (m - z.2)) % m
  let T := (P ×ˢ P).filter fun z => (F z.1 + d) % m = F z.2
  let U := ((A ×ˢ A) ×ˢ (range w ×ˢ range w)).filter fun z => D z.1 = V z.2
  have he : T.card = U.card := by
    refine card_bij' (fun z _ => ((z.2.1, z.1.1), (z.1.2, z.2.2)))
      (fun z _ => ((z.1.2, z.2.1), (z.1.1, z.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨⟨a, i⟩, b, j⟩ hz
      simp only [P, T, U, F, D, V, mem_filter, mem_product, Nat.mod_add_mod] at hz ⊢
      obtain ⟨⟨⟨ha, hi⟩, hb, hj⟩, heq⟩ := hz
      exact ⟨⟨⟨hb, ha⟩, hi, hj⟩, (shift_diff (mem_range.mp (hA ha))
        ((mem_range.mp hj).trans_le hw)).mp heq⟩
    · rintro ⟨⟨b, a⟩, i, j⟩ hz
      simp only [P, T, U, F, D, V, mem_filter, mem_product, Nat.mod_add_mod] at hz ⊢
      obtain ⟨⟨⟨hb, ha⟩, hi, hj⟩, heq⟩ := hz
      exact ⟨⟨⟨ha, hi⟩, hb, hj⟩, (shift_diff (mem_range.mp (hA ha))
        ((mem_range.mp hj).trans_le hw)).mpr heq⟩
  have ht : Set.MapsTo (fun z => F z.1) (T : Set ((ℕ × ℕ) × (ℕ × ℕ))) (range m) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
  have hu : Set.MapsTo (fun z => D z.1) (U : Set ((ℕ × ℕ) × (ℕ × ℕ))) (range m) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
  apply Eq.trans _ (he.trans _)
  · rw [card_eq_sum_card_fiberwise ht]
    refine sum_congr rfl fun n hn => ?_
    unfold value
    rw [← card_product, Nat.mod_eq_of_lt (mem_range.mp hn)]
    apply congrArg Finset.card
    ext ⟨p, q⟩
    simp only [T, P, F, mem_filter, mem_product]
    grind
  · rw [card_eq_sum_card_fiberwise hu]
    refine sum_congr rfl fun t _ => ?_
    unfold delta shifted
    rw [← card_product]
    apply congrArg Finset.card
    ext ⟨p, q⟩
    simp only [U, D, V, mem_filter, mem_product]
    grind

private theorem shifted_le (hw : w ≤ m) (d n : ℕ) : shifted m w d n ≤ w := by
  unfold shifted
  apply le_trans _ (card_range w).le
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ hz => (mem_product.mp (mem_filter.mp hz).1).2
  · rintro ⟨a, b⟩ hx ⟨c, e⟩ hy (he : b = e)
    subst e
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
    obtain ⟨h₃, h₄⟩ := mem_filter.mp hy
    have hd : a + d + (m - b) ≡ c + d + (m - b) [MOD m] := Eq.trans h₂ (Eq.symm h₄)
    have hac : a ≡ c [MOD m] := (hd.add_right_cancel' _).add_right_cancel' _
    exact Prod.ext (hac.eq_of_lt_of_lt ((mem_range.mp (mem_product.mp h₁).1).trans_le hw)
      ((mem_range.mp (mem_product.mp h₃).1).trans_le hw)) rfl

private theorem corr_zero (h : IsBounded m r A) (hm : 0 < m) (hr : r ≤ 7) (hw : w ≤ m)
    (d : ℕ) :
    3 * w ^ 2 ≤ (∑ n ∈ range m, value m A w n * value m A w (n + d)) + 6 * A.card * w := by
  have hsum : ∑ t ∈ range m, shifted m w d t = w ^ 2 := by
    unfold shifted
    have hmap : Set.MapsTo (fun z : ℕ × ℕ => (z.1 + d + (m - z.2)) % m)
        (↑(range w ×ˢ range w)) (range m) := fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
    rw [← card_eq_sum_card_fiberwise hmap, card_product, card_range, sq]
  have hpt : ∀ t ∈ range m, 3 * shifted m w d t ≤
      delta m A t * shifted m w d t + (3 - delta m A t) * w := by
    intro t _
    calc
      _ ≤ (delta m A t + (3 - delta m A t)) * shifted m w d t :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (shifted_le hw d t)) _
  have hh := sum_le_sum hpt
  rw [← mul_sum, hsum, sum_add_distrib, ← sum_mul] at hh
  rw [corr_eq hm h.1 hw]
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.delta_deficit hm hr)) _)

theorem corr (h : IsBounded m r A) (hm : 0 < m) (hr : r ≤ 7) (hw : w ≤ m)
    (s t : ℕ) :
    3 * w ^ 2 ≤ (∑ n ∈ range m, value m A w (n + s) * value m A w (n + t)) +
      6 * A.card * w := by
  let d := m - s % m + t
  have he : s + d ≡ t [MOD m] := by
    have hh := (Nat.mod_modEq s m).symm.add_right d
    rw [show s % m + d = m + t by dsimp [d]; have := Nat.mod_lt s hm; omega] at hh
    exact hh.trans Nat.add_modEq_left
  have hh := corr_zero h hm hr hw d
  rw [← rotate hm (fun n => value m A w n * value m A w (n + d)) s] at hh
  convert hh using 2
  refine sum_congr rfl fun n _ => ?_
  unfold value
  simp only [Nat.mod_mod, Nat.mod_add_mod, add_assoc]
  rw [show (n + (s + d)) % m = (n + t) % m from he.add_left n]

theorem zero (h : IsBounded m r A) {a : ℕ} (_ha : a ∈ A) {x : ℕ} (hx : w + x < gap m A a) :
    value m A w (x + (a + w)) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨b, i⟩ hz
  obtain ⟨hz₁, hz₂⟩ := mem_filter.mp hz
  obtain ⟨hb, hi⟩ := mem_product.mp hz₁
  have hi' : i < w := mem_range.mp hi
  have hb' : b < m := mem_range.mp (h.1 hb)
  have he : a + (w + x - i) ≡ b [MOD m] := by
    apply Nat.ModEq.add_right_cancel' i
    rw [show a + (w + x - i) + i = x + (a + w) by omega]
    exact Eq.symm hz₂
  have hle : gap m A a ≤ w + x - i := by
    refine Nat.sInf_le (s := {d | 0 < d ∧ (a + d) % m ∈ A}) ⟨by omega, ?_⟩
    rw [show (a + (w + x - i)) % m = b from Eq.trans he (Nat.mod_eq_of_lt hb')]
    exact hb
  omega

end Window
namespace Window
open Finset
variable {m k w q s : ℕ} {f : ℕ → ℕ}

/-! ### Five translates of a window

Let q be the ceiling of m/5. If the zero interval has length q+s, consider
the five shifts 0, d, d+q, d+2q, d+3q for either d=q or d=q+s. At each
position at least one entry vanishes. Cauchy on the remaining four entries
has almost no slack, because the correlation lower bound is three quarters
of the upper bound on the squared norm. The slack controls the discrepancy
between the first two entries whenever one of the last three vanishes. -/

def discrepancy (a b : ℕ) : ℕ := (a - b) + (b - a)

private theorem discrepancy_sq (a b : ℕ) :
    discrepancy a b ^ 2 + 2 * (a * b) = a ^ 2 + b ^ 2 := by
  unfold discrepancy
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    have he := Nat.sub_add_cancel h
    linarith only [congrArg (· ^ 2) he, congrArg (· * a) he]
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    have he := Nat.sub_add_cancel h
    linarith only [congrArg (· ^ 2) he, congrArg (· * b) he]

private theorem four_terms (a b c d : ℕ) :
    discrepancy a b ^ 2 + 2 * (a*b + a*c + a*d + b*c + b*d + c*d) ≤
      3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have aux (x y : ℕ) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
    have := discrepancy_sq x y
    omega
  linarith only [discrepancy_sq a b, aux a c, aux a d, aux b c, aux b d, aux c d]

private theorem five_terms (a b c d e u : ℕ)
    (h : (u = 0 ∧ (a = 0 ∨ b = 0)) ∨ (u = discrepancy a b ∧ (c = 0 ∨ d = 0 ∨ e = 0))) :
    u ^ 2 + 2 * (a*b + a*c + a*d + a*e + b*c + b*d + b*e + c*d + c*e + d*e) ≤
      3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · linarith only [four_terms b c d e, Nat.zero_le (discrepancy b c ^ 2)]
  · linarith only [four_terms a c d e, Nat.zero_le (discrepancy a c ^ 2)]
  · simpa using four_terms a b d e
  · simpa using four_terms a b c e
  · simpa using four_terms a b c d

def errorAt (f : ℕ → ℕ) (m q d x : ℕ) : ℕ :=
  if q ≤ x ∧ x + d < m then discrepancy (f x) (f (x + d)) else 0

private theorem wrap_zero (hf : ∀ x, f (x + m) = f x)
    (hz : ∀ x < q + s, f x = 0) {a : ℕ} (ha : m ≤ a) (hb : a < m + (q + s)) : f a = 0 := by
  rw [← Nat.sub_add_cancel ha, hf]
  exact hz _ (by omega)

private theorem cover_five (hmq : m ≤ 5 * q) (hf : ∀ x, f (x + m) = f x)
    (hz : ∀ x < q + s, f x = 0) {d : ℕ} (hd : q ≤ d) (hd' : d ≤ q + s)
    (x : ℕ) (hx : x < m) :
    (errorAt f m q d x = 0 ∧ (f x = 0 ∨ f (x + d) = 0)) ∨
      (errorAt f m q d x = discrepancy (f x) (f (x + d)) ∧
        (f (x + (d + q)) = 0 ∨ f (x + (d + 2 * q)) = 0 ∨ f (x + (d + 3 * q)) = 0)) := by
  unfold errorAt
  split
  · refine .inr ⟨rfl, ?_⟩
    by_cases h : m ≤ x + (d + q)
    · exact .inl (wrap_zero hf hz h (by omega))
    by_cases h' : m ≤ x + (d + 2 * q)
    · exact .inr (.inl (wrap_zero hf hz h' (by omega)))
    · exact .inr (.inr (wrap_zero hf hz (by omega) (by omega)))
  · refine .inl ⟨rfl, ?_⟩
    by_cases h : x < q
    · exact .inl (hz _ (by omega))
    · exact .inr (wrap_zero hf hz (by omega) (by omega))

structure Profile (f : ℕ → ℕ) (m k w : ℕ) : Prop where
  cyclic : ∀ x, f (x + m) = f x
  total : ∑ n ∈ range m, f n = k * w
  upper : ∀ a, ∑ n ∈ range m, f (n + a) ^ 2 ≤ 4 * w ^ 2 + 7 * k * w
  lower : ∀ a b, 3 * w ^ 2 ≤ (∑ n ∈ range m, f (n + a) * f (n + b)) + 6 * k * w

theorem Profile.energy (P : Profile f m k w) (hmq : m ≤ 5 * q)
    (hz : ∀ x < q + s, f x = 0) {d : ℕ} (hd : q ≤ d) (hd' : d ≤ q + s) :
    ∑ n ∈ range m, errorAt f m q d n ^ 2 ≤ 225 * k * w := by
  let b := d + q
  let c := d + 2 * q
  let e := d + 3 * q
  have hpt := fun n (hn : n ∈ range m) =>
    five_terms (f n) (f (n + d)) (f (n + b)) (f (n + c)) (f (n + e))
      (errorAt f m q d n) (cover_five hmq P.cyclic hz hd hd' n (mem_range.mp hn))
  have hh := sum_le_sum hpt
  simp only [sum_add_distrib, ← mul_sum] at hh
  have hu := P.upper 0
  have hl := P.lower 0
  simp only [add_zero] at hu hl
  linarith only [hh, hu, P.upper d, P.upper b, P.upper c, P.upper e, hl d, hl b, hl c,
    hl e, P.lower d b, P.lower d c, P.lower d e, P.lower b c, P.lower b e, P.lower c e]

theorem Profile.error_bound (P : Profile f m k w) (hmq : m ≤ 5 * q)
    (hz : ∀ x < q + s, f x = 0) {d : ℕ} (hd : q ≤ d) (hd' : d ≤ q + s) :
    (∑ n ∈ range m, errorAt f m q d n) ^ 2 ≤ m * (225 * k * w) := by
  have hh := sq_sum_le_card_mul_sum_sq (s := range m) (f := errorAt f m q d)
  rw [Nat.cast_id, card_range] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (P.energy hmq hz hd hd'))

open Finset
variable {m k w q s : ℕ} {f : ℕ → ℕ}

private theorem shift_sum_le (g : ℕ → ℕ) {a b c : ℕ} (h : a + b ≤ c) :
    ∑ i ∈ range b, g (a + i) ≤ ∑ i ∈ range c, g i := by
  apply le_trans _ (sum_le_sum_of_subset (f := g) (range_mono h))
  rw [sum_range_add]
  exact Nat.le_add_left _ _

/-- Compare x and x+s by passing through x+s+q. The two error sums
control the mass gained by moving the right endpoint of a prefix_bound by s. -/
private theorem prefix_step (hz : ∀ x < q + s, f x = 0) {N : ℕ} (hN : N + q ≤ m) :
    (∑ i ∈ range N, f i) ≤ (∑ i ∈ range (N - s), f i) +
      (∑ i ∈ range m, errorAt f m q q i) + (∑ i ∈ range m, errorAt f m q (q + s) i) := by
  rcases le_or_gt s N with hs | hs
  · have hpt : ∀ i ∈ range (N - s), f (s + i) ≤
        f i + errorAt f m q q (s + i) + errorAt f m q (q + s) i := by
      intro i hi
      have hi' := mem_range.mp hi
      by_cases h : i < q
      · rw [hz _ (by omega)]
        exact Nat.zero_le _
      · unfold errorAt
        rw [ite_eq_left (show q ≤ s + i ∧ s + i + q < m by omega),
          ite_eq_left (show q ≤ i ∧ i + (q + s) < m by omega),
          show s + i + q = i + (q + s) by omega]
        unfold discrepancy
        omega
    have hh := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib] at hh
    have hf : (∑ i ∈ range N, f i) = ∑ i ∈ range (N - s), f (s + i) := by
      have he : ∑ i ∈ range s, f i = 0 :=
        sum_eq_zero fun i hi => hz i ((mem_range.mp hi).trans_le (by omega))
      simpa only [Nat.add_sub_of_le hs, he, zero_add] using sum_range_add f s (N - s)
    rw [hf]
    exact hh.trans (Nat.add_le_add (Nat.add_le_add_left
      (shift_sum_le _ (show s + (N - s) ≤ m by omega)) _)
      (sum_le_sum_of_subset (range_mono (by omega : N - s ≤ m))))
  · have hf : ∑ i ∈ range N, f i = 0 :=
      sum_eq_zero fun i hi => hz i ((mem_range.mp hi).trans_le (by omega))
    rw [hf]
    exact Nat.zero_le _

private theorem prefix_bound (hz : ∀ x < q + s, f x = 0) {N t : ℕ} (hN : N + q ≤ m)
    (hnt : N ≤ t * s) :
    (∑ i ∈ range N, f i) ≤ t * ((∑ i ∈ range m, errorAt f m q q i) +
      (∑ i ∈ range m, errorAt f m q (q + s) i)) := by
  induction t generalizing N with
  | zero =>
    have hn : N = 0 := by simpa using hnt
    simp [hn]
  | succ t ih =>
    rw [Nat.succ_mul] at hnt ⊢
    have hh := ih (N := N - s) (by omega) (by omega)
    exact (prefix_step hz hN).trans (by rw [add_assoc]; exact Nat.add_le_add_right hh _)

private theorem tail_bound (f : ℕ → ℕ) (hq : 3 * q ≤ m) :
    ∑ i ∈ range m, f i ≤ 2 * (∑ i ∈ range (m - q), f i) +
      (∑ i ∈ range m, errorAt f m q q i) := by
  have hpt : ∀ i ∈ range q, f (m - q + i) ≤ f (m - 2 * q + i) +
      errorAt f m q q (m - 2 * q + i) := by
    intro i hi
    have hi' := mem_range.mp hi
    unfold errorAt
    rw [ite_eq_left (show q ≤ m - 2 * q + i ∧ m - 2 * q + i + q < m by omega),
      show m - 2 * q + i + q = m - q + i by omega]
    unfold discrepancy
    omega
  have hh := sum_le_sum hpt
  rw [sum_add_distrib] at hh
  have hf := shift_sum_le f (show m - 2 * q + q ≤ m - q by omega)
  have he := shift_sum_le (errorAt f m q q) (show m - 2 * q + q ≤ m by omega)
  have hcut := sum_range_add f (m - q) q
  rw [Nat.sub_add_cancel (by omega : q ≤ m)] at hcut
  omega

theorem Profile.obstruction (P : Profile f m k w) (hk : 0 < k) (hkm : m ≤ k ^ 2)
    (hw : 0 < w) (hmq : m ≤ 5 * q) (hq : 3 * q ≤ m)
    (hz : ∀ x < q + s, f x = 0) {t : ℕ} (ht : m ≤ t * s) :
    w ≤ 225 * (4 * t + 1) ^ 2 * k := by
  let E := max (∑ i ∈ range m, errorAt f m q q i) (∑ i ∈ range m, errorAt f m q (q + s) i)
  have hE : E ^ 2 ≤ m * (225 * k * w) := by
    unfold E
    rcases le_total (∑ i ∈ range m, errorAt f m q q i)
        (∑ i ∈ range m, errorAt f m q (q + s) i) with h | h
    · rw [max_eq_right h]
      exact P.error_bound hmq hz (by omega) le_rfl
    · rw [max_eq_left h]
      exact P.error_bound hmq hz le_rfl (by omega)
  have hmass : k * w ≤ (4 * t + 1) * E := by
    have hp := prefix_bound (m := m) hz (N := m - q) (by omega) (t := t) (by omega)
    have ha : (∑ i ∈ range m, errorAt f m q q i) ≤ E := le_max_left _ _
    have hb : (∑ i ∈ range m, errorAt f m q (q + s) i) ≤ E := le_max_right _ _
    linarith only [tail_bound f hq, P.total, hp, ha, Nat.mul_le_mul_left t ha,
      Nat.mul_le_mul_left t hb]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k ^ 2 * w by positivity)
  calc
    _ = (k * w) ^ 2 := by ring
    _ ≤ ((4 * t + 1) * E) ^ 2 := Nat.pow_le_pow_left hmass _
    _ ≤ (4 * t + 1) ^ 2 * (k ^ 2 * (225 * k * w)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (hE.trans (Nat.mul_le_mul_right _ hkm))
    _ = _ := by ring

end Window
open Finset
variable {m r w : ℕ} {A : Finset ℕ}

theorem IsBounded.gap_five_windows (h : IsBounded m r A) (hr : r ≤ 7)
    (hm : 0 < m) {q s t : ℕ} (hmq : m ≤ 5 * q) (hq : 3 * q ≤ m) (ht : m ≤ t * s)
    (hw : 0 < w) (hG : w + (q + s) ≤ largestGap m A) :
    w ≤ 225 * (4 * t + 1) ^ 2 * A.card := by
  obtain ⟨a, ha, hga⟩ := exists_mem_eq_sup A (h.nonempty hm) (gap m A)
  change largestGap m A = gap m A a at hga
  let f n := Window.value m A w (n + (a + w))
  have hwm : w ≤ m := by have := h.largestGap_bound; omega
  have P : Window.Profile f m A.card w := by
    refine ⟨?_, Window.mass hm A w (a + w), ?_, ?_⟩
    · intro n
      dsimp only [f, Window.value]
      rw [show n + m + (a + w) = n + (a + w) + m by omega, Nat.add_mod_right]
    · intro x
      simpa only [f, add_assoc] using Window.norm h hm hr hwm (x + (a + w))
    · intro x y
      simpa only [f, add_assoc] using Window.corr h hm hr hwm (x + (a + w)) (y + (a + w))
  have hz : ∀ x < q + s, f x = 0 := fun x hx => Window.zero h ha (by omega)
  exact P.obstruction (card_pos.mpr (h.nonempty hm)) h.card_bounds.1 hw hmq hq hz ht

/-- An integral, finite gap bound with a free positive parameter t. -/
theorem IsBounded.gap_fifth_finite (h : IsBounded m r A) (hr : r ≤ 7) (hm : 6 ≤ m)
    {t : ℕ} (ht : 0 < t) :
    largestGap m A ≤ (m + 4) / 5 + m / t + 225 * (4 * t + 1) ^ 2 * A.card + 1 := by
  by_contra! hbig
  have hts : m ≤ t * (m / t + 1) := by
    rw [mul_add, mul_one]
    have hdiv := Nat.mod_add_div m t
    have hmod := Nat.mod_lt m ht
    omega
  have hh := h.gap_five_windows hr (by omega) (q := (m + 4) / 5) (by omega) (by omega) hts
    (w := 225 * (4 * t + 1) ^ 2 * A.card + 1) (by omega) (by omega)
  omega

theorem IsBounded.gap_fifth_estimate (h : IsBounded m r A) (hr : r ≤ 7)
    {t : ℕ} (ht : 0 < t) (hm : (7 * (t * (225 * (4 * t + 1) ^ 2 + 2))) ^ 2 + 6 ≤ m) :
    5 * t * largestGap m A ≤ (t + 10) * m := by
  let C := 225 * (4 * t + 1) ^ 2
  have hm6 : 6 ≤ m := by omega
  have hk : 7 * (t * (C + 2)) ≤ A.card := by
    by_contra! hn
    have hle := h.card_bounds.1.trans (Nat.pow_le_pow_left hn.le 2)
    dsimp only [C] at hle
    omega
  have hk0 : 0 < A.card := card_pos.mpr (h.nonempty (by omega))
  have herror : t * (C + 2) * A.card ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 7 by decide)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right A.card hk).trans
      ((le_of_eq (sq A.card).symm).trans (h.card_bounds.2.trans (Nat.mul_le_mul_right _ hr)))
  have hfin : largestGap m A ≤ (m + 4) / 5 + m / t + C * A.card + 1 :=
    h.gap_fifth_finite hr hm6 ht
  have hq : 5 * ((m + 4) / 5) ≤ m + 4 := by omega
  have hdiv : t * (m / t) ≤ m := Nat.mul_div_le _ _
  linarith only [Nat.mul_le_mul_left (5 * t) hfin, Nat.mul_le_mul_left t hq,
    hdiv, herror, Nat.mul_le_mul_left t (show 1 ≤ A.card from hk0), Nat.zero_le t]

/-- Uniform over all bases with cap at most seven, for arbitrary moduli. -/
theorem gap_fifth_uniform :
    ∀ ε : ℝ, 1 / 5 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ (r : ℕ) (A : Finset ℕ),
      IsBounded m r A → r ≤ 7 → (largestGap m A : ℝ) / m ≤ ε := by
  intro ε hε
  have hden : 0 < 5 * ε - 1 := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt (10 / (5 * ε - 1))
  have ht' : 0 < (t : ℝ) := (by positivity : 0 < 10 / (5 * ε - 1)).trans ht
  have htn : 0 < t := by exact_mod_cast ht'
  have hcoef : (t : ℝ) + 10 ≤ 5 * t * ε := by linarith only [(div_lt_iff₀ hden).mp ht]
  refine ⟨(7 * (t * (225 * (4 * t + 1) ^ 2 + 2))) ^ 2 + 6, ?_⟩
  intro m hm r A h hr
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hle : 5 * (t : ℝ) * largestGap m A ≤ (t + 10 : ℝ) * m := by
    exact_mod_cast h.gap_fifth_estimate hr htn hm
  apply (div_le_iff₀ hm').mpr
  apply le_of_mul_le_mul_left _ (show 0 < (5 : ℝ) * t by positivity)
  rw [← mul_assoc]
  exact hle.trans (mul_le_mul_of_nonneg_right hcoef hm'.le)

theorem extremalSets_largestGap_fifth :
    ∀ ε : ℝ, 1 / 5 < ε → ∃ M : ℕ, ∀ m ≥ M, ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, (largestGap m A : ℝ) / m ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := gap_fifth_uniform ε hε
  exact ⟨M, fun m hm hr A hA => hM m hm _ A hA hr⟩



/-! ### Round 3 modulus comparison -/
open Finset
namespace Lift

/-! ### A counting lemma shared by both changes of modulus

Use a consecutive interval of length q + floor(m/2) as the allowed set of lifts.
Every sum from q−1 through q+m−2 can then realize any prescribed pair of residues
whose sum agrees modulo q. At each target modulo m the available lifts split into
at most four intervals of width q with fixed integer sum, or three if m ≥ 2q. -/

variable {m n q r : ℕ}

theorem representative (hq : 0 < q) (hqm : q ≤ m) (hn : n < m) :
    ∃ t : ℕ, q ≤ t + 1 ∧ t + 2 ≤ q + m ∧ t % m = n := by
  by_cases h : q ≤ n + 1
  · exact ⟨n, h, by omega, Nat.mod_eq_of_lt hn⟩
  · exact ⟨n + m, by omega, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hn]⟩

theorem lift_pair (hq : 0 < q) {t x y : ℕ} (ht : q ≤ t + 1) (ht' : t + 2 ≤ q + m)
    (he : x + y ≡ t [MOD q]) :
    ∃ a b : ℕ, a < q + m / 2 ∧ b < q + m / 2 ∧ a + b = t ∧
      a ≡ x [MOD q] ∧ b ≡ y [MOD q] := by
  let lo := t + 1 - (q + m / 2)
  let a := lo + (x + (q - lo % q)) % q
  have hlim : lo ≤ a ∧ a < lo + q :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hq) _⟩
  have ha : a ≡ x [MOD q] := by
    unfold a Nat.ModEq
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod lo, add_left_comm,
      Nat.add_sub_of_le (Nat.mod_lt lo hq).le, Nat.add_mod_right]
  have hbound : a ≤ t ∧ a < q + m / 2 ∧ t - a < q + m / 2 := by
    dsimp only [lo] at hlim
    omega
  refine ⟨a, t - a, hbound.2.1, hbound.2.2, Nat.add_sub_of_le hbound.1, ha, ?_⟩
  apply ha.add_left_cancel
  rw [Nat.add_sub_of_le hbound.1]
  exact he.symm

theorem sum_cases {x : ℕ} (hx : x < 3 * m) (he : x % m = n) :
    x = n ∨ x = n + m ∨ x = n + 2 * m := by
  by_cases h : x < m
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  rw [Nat.mod_eq_sub_mod (by omega : x ≥ m)] at he
  by_cases h' : x - m < m
  · rw [Nat.mod_eq_of_lt h'] at he
    omega
  rw [Nat.mod_eq_sub_mod (by omega : x - m ≥ m), Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem count {α : Type} (S : Finset α) (x y : α → ℕ)
    (hqm : q ≤ m) (hmq : m ≤ 4 * q) (hn : n < m)
    (hxy : ∀ z ∈ S, x z < q + m / 2 ∧ y z < q + m / 2 ∧ (x z + y z) % m = n)
    (hs : ∀ t lo : ℕ,
      (S.filter fun z => x z + y z = t ∧ lo ≤ x z ∧ x z < lo + q).card ≤ r) :
    S.card ≤ (if 2 * q ≤ m then 3 else 4) * r := by
  classical
  let E (t : ℕ) := S.filter fun z => x z + y z = t
  let B (t a b : ℕ) := S.filter fun z => x z + y z = t ∧ a ≤ x z ∧ x z < b
  have hw (t lo i : ℕ) : (B t lo (lo + i * q)).card ≤ i * r := by
    induction i with
    | zero => simp [B]
    | succ i hi =>
      rw [Nat.succ_mul, Nat.succ_mul, ← add_assoc]
      have hsub : B t lo (lo + i * q + q) ⊆ B t lo (lo + i * q) ∪
          B t (lo + i * q) (lo + i * q + q) := by
        intro z hz
        simp only [B, mem_filter, mem_union] at hz ⊢
        by_cases h : x z < lo + i * q
        · exact .inl ⟨hz.1, hz.2.1, hz.2.2.1, h⟩
        · exact .inr ⟨hz.1, hz.2.1, le_of_not_gt h, hz.2.2.2⟩
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add hi (hs t _)))
  have he (t i : ℕ) (h : ∀ a b : ℕ, a < q + m / 2 → b < q + m / 2 →
      a + b = t → a < (t + 1 - (q + m / 2)) + i * q) : (E t).card ≤ i * r := by
    apply le_trans _ (hw t (t + 1 - (q + m / 2)) i)
    apply card_le_card
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := mem_filter.mp hz
    obtain ⟨ha, hb, _⟩ := hxy z hz₁
    exact mem_filter.mpr ⟨hz₁, hz₂, by omega, h _ _ ha hb hz₂⟩
  have hsum : S.card ≤ (E n).card + (E (n + m)).card + (E (n + 2 * m)).card := by
    have hsub : S ⊆ E n ∪ E (n + m) ∪ E (n + 2 * m) := by
      intro z hz
      obtain ⟨hx, hy, hz'⟩ := hxy z hz
      rcases sum_cases (by omega : x z + y z < 3 * m) hz' with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz, h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hz, h⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  split
  · have h₂ := he (n + 2 * m) 0 (by intros; omega)
    by_cases h : n < q
    · have h₀ := he n 1 (by intros; omega)
      have h₁ := he (n + m) 2 (by intros; omega)
      omega
    by_cases h' : n < 2 * q
    · have h₀ := he n 2 (by intros; omega)
      have h₁ := he (n + m) 1 (by intros; omega)
      omega
    · have h₀ := he n 3 (by intros; omega)
      have h₁ := he (n + m) 0 (by intros; omega)
      omega
  · have h₁ := he (n + m) 2 (by intros; omega)
    by_cases h : n < q
    · have h₀ := he n 1 (by intros; omega)
      have h₂ := he (n + 2 * m) 1 (by intros; omega)
      omega
    · have h₀ := he n 2 (by intros; omega)
      have h₂ := he (n + 2 * m) 0 (by intros; omega)
      omega

open Finset
variable {m n q r : ℕ} {A : Finset ℕ}

end Lift

/-- Lift a basis from q to any m between q and 4q. For m in the upper half of
this interval the price is at most three instead of four. -/
theorem IsBounded.lift_modulus (h : IsBounded q r A) (hq : 0 < q) (hqm : q ≤ m)
    (hmq : m ≤ 4 * q) :
    ∃ B, IsBounded m ((if 2 * q ≤ m then 3 else 4) * r) B := by
  let X := (range (q + m / 2)).filter (fun a => a % q ∈ A)
  let B := X.image (fun a => a % m)
  have hm : 0 < m := hq.trans_le hqm
  refine ⟨B, ?_, fun n hn => ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (Nat.mod_lt _ hm)
  · obtain ⟨t, ht, ht', htn⟩ := Lift.representative hq hqm hn
    obtain ⟨x, hx, y, hy, he⟩ := h.rep (Nat.mod_lt t hq)
    obtain ⟨a, b, ha, hb, hab, hax, hby⟩ := Lift.lift_pair hq ht ht' (x := x) (y := y) he
    have hc : a % q = x := Eq.trans hax (Nat.mod_eq_of_lt (mem_range.mp (h.1 hx)))
    have hd : b % q = y := Eq.trans hby (Nat.mod_eq_of_lt (mem_range.mp (h.1 hy)))
    have ha' : a ∈ X := mem_filter.mpr ⟨mem_range.mpr ha, hc.symm ▸ hx⟩
    have hb' : b ∈ X := mem_filter.mpr ⟨mem_range.mpr hb, hd.symm ▸ hy⟩
    apply card_pos.mpr
    exact ⟨(a % m, b % m), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ ha', mem_image_of_mem _ hb'⟩,
      (Nat.add_mod a b m).symm.trans (by rw [hab, htn])⟩⟩
  · let S := (X ×ˢ X).filter fun z => (z.1 + z.2) % m = n
    have le : sigma m B n ≤ S.card := by
      apply card_le_card_of_surjOn (fun z : ℕ × ℕ => (z.1 % m, z.2 % m))
      rintro ⟨c, d⟩ hz
      obtain ⟨hz₁, hz₂⟩ := mem_filter.mp hz
      obtain ⟨hc, hd⟩ := mem_product.mp hz₁
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩,
        (Nat.add_mod a b m).trans hz₂⟩, rfl⟩
    refine le.trans (Lift.count S Prod.fst Prod.snd hqm hmq hn ?_ ?_)
    · intro z hz
      obtain ⟨hz₁, hz₂⟩ := mem_filter.mp hz
      obtain ⟨ha, hb⟩ := mem_product.mp hz₁
      exact ⟨mem_range.mp (mem_filter.mp ha).1, mem_range.mp (mem_filter.mp hb).1, hz₂⟩
    · intro t lo
      apply le_trans _ (h.2 _ (Nat.mod_lt t hq)).2
      unfold sigma
      apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1 % q, z.2 % q))
      · intro z hz
        obtain ⟨hS, he, _⟩ := mem_filter.mp hz
        obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hS).1
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩,
          (Nat.add_mod _ _ _).symm.trans (congrArg (· % q) he)⟩
      · rintro ⟨a, b⟩ hz ⟨c, d⟩ hw he
        obtain ⟨_, hab, ha, ha'⟩ := mem_filter.mp hz
        obtain ⟨_, hcd, hc, hc'⟩ := mem_filter.mp hw
        have hm' : a ≡ c [MOD q] := congrArg Prod.fst he
        simp only at hab ha ha' hcd hc hc'
        have hac : a = c := le_antisymm (hm'.le_of_lt_add (by omega))
          (hm'.symm.le_of_lt_add (by omega))
        exact Prod.ext hac (by omega)

theorem ruzsaNumber_comparison (hq : 0 < q) (hqm : q ≤ m) (hmq : m ≤ 4 * q) :
    ruzsaNumber m ≤ (if 2 * q ≤ m then 3 else 4) * ruzsaNumber q := by
  obtain ⟨_, hA⟩ := extremalSets_nonempty q
  obtain ⟨_, hB⟩ := IsBounded.lift_modulus hA hq hqm hmq
  exact hB.ruzsaNumber_le

theorem ruzsa_structural_bounds_round2 :
    (ruzsaNumber 0 = 0 ∧ extremalSets 0 = {∅}) ∧
    (∀ m : ℕ, (extremalSets m).Nonempty ∧ ruzsaNumber m ≤ m) ∧
    (∀ m d : ℕ, 0 < d → d ≤ m → ruzsaNumber m ≤ d + (m - 1) / d) ∧
    (∀ m : ℕ, 46 ≤ m → 6 ≤ ruzsaNumber m ∧
      ∀ A : Finset ℕ, IsBounded m 6 A → ruzsaNumber m = 6 ∧ A ∈ extremalSets m) ∧
    (∀ (m r : ℕ) (A : Finset ℕ), IsBounded m r A →
      (m ≤ A.card ^ 2 ∧ A.card ^ 2 ≤ r * m) ∧
      (Real.sqrt m ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ Real.sqrt ((r : ℝ) * m)) ∧
      2 * m ≤ A.card ^ 2 + A.card ∧
      2 * largestGap m A ≤ m + 1 ∧
      (∀ a ∈ A, (0 < gap m A a ∧ (a + gap m A a) % m ∈ A) ∧
        ∀ t : ℕ, 0 < t → sigma m A ((a + a + t) % m) ≤ m + t + 1 - 2 * gap m A a) ∧
      (∀ t : ℕ, IsBounded m r (A.image (fun x => (x + t) % m)) ∧
        (A.image (fun x => (x + t) % m)).card = A.card) ∧
      (IsBounded m r (A.image (fun x => (m - x) % m)) ∧
        (A.image (fun x => (m - x) % m)).card = A.card) ∧
      (∀ x < m, x ∉ A → (IsBounded m r (insert x A) ↔
        ∀ b ∈ insert x A, sigma m A ((x + b) % m) + (if b = x then 1 else 2) ≤ r))) ∧
    (∀ (m : ℕ) (A : Finset ℕ) (x : ℕ), A ∈ extremalSets m → x < m → x ∉ A →
      sigma m A ((x + x) % m) < ruzsaNumber m →
      (∀ b ∈ A, sigma m A ((x + b) % m) + 2 ≤ ruzsaNumber m) →
      ∃ A₁ ∈ extremalSets m, ∃ A₂ ∈ extremalSets m, A₁.card ≠ A₂.card) ∧
    (∀ (m r : ℕ) (A : Finset ℕ), IsBounded m r A → 0 < m → Even m →
      let k := A.card
      let e := (A.filter Even).card
      let o := (A.filter (fun a => ¬Even a)).card
      (∑ n ∈ (range m).filter Even, sigma m A n = e ^ 2 + o ^ 2) ∧
      (∑ n ∈ (range m).filter (fun n => ¬Even n), sigma m A n = 2 * e * o) ∧
      ((m / 2 ≤ e ^ 2 + o ^ 2 ∧ e ^ 2 + o ^ 2 ≤ r * (m / 2)) ∧
        (m ≤ 2 * e * o ∧ 2 * e * o ≤ r * (m / 2))) ∧
      |evenProportion A - 1 / 2| ≤ Real.sqrt (((r : ℝ) - 2) / (4 * (r + 2))) ∧
      (∀ s : ℕ, 2 ≤ s → Even s → r ≤ s + 1 →
        ((k : ℝ) ^ 2 - k) ^ 2 + (((e : ℝ) - o) ^ 2 - k) ^ 2 + 2 * s * (m : ℝ) ^ 2 ≤
          m * (((s : ℝ) + 1) * (k : ℝ) ^ 2 + (s - 1) * (k : ℝ))) ∧
      (r ≤ 7 → 7 * ((e : ℝ) - o) ^ 2 + 72 ≤ (k : ℝ) ^ 2 + 54 * k ∧
        |evenProportion A - 1 / 2| ≤ Real.sqrt
          (((k : ℝ) ^ 2 + 54 * k - 72) / (28 * (k : ℝ) ^ 2)))) ∧
    (∀ ε : ℝ, 1 / 2 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ A ∈ extremalSets m,
      (largestGap m A : ℝ) / m ≤ ε) ∧
    (∀ ε : ℝ, Real.sqrt (1 / 28) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m → ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε) ∧
    (∀ (m r : ℕ) (A : Finset ℕ), IsBounded m r A → 0 < m → r ≤ 7 →
      let k := A.card
      let G := largestGap m A
      (3 * m + 3 ≤ k ^ 2 + 5 * k ∧ k ^ 2 + 10 ≤ 4 * m + 7 * k) ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ m → k ^ 2 * h ≤ (m - G + h) * (4 * h + 7 * k - 10)) ∧
      (∀ t : ℕ, 0 < t → 4 * t * G ≤ (t + 7) * m + (4 * t + 5) * t * k)) ∧
    (∀ (m : ℕ) (A : Finset ℕ), IsBounded m 6 A →
      ∀ h : ℕ, 1 ≤ h → h ≤ largestGap m A →
        A.card ^ 2 * h ≤ (m - largestGap m A + h) * (4 * h + 7 * A.card - 10)) ∧
    (∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ (r : ℕ) (A : Finset ℕ),
      IsBounded m r A → r ≤ 7 → (largestGap m A : ℝ) / m ≤ ε) ∧
    (∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m →
      ∀ (r : ℕ) (A : Finset ℕ), IsBounded m r A → r ≤ 7 →
        |evenProportion A - 1 / 2| ≤ ε) ∧
    (∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, (largestGap m A : ℝ) / m ≤ ε) ∧
    (∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m → ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε) ∧
    ((∃ M₀ : ℕ, ∀ m ≥ M₀, ruzsaNumber m ≤ 7) →
      (∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ A ∈ extremalSets m,
        (largestGap m A : ℝ) / m ≤ ε) ∧
      (∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m →
        ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε)) ∧
    (ruzsaNumber 103 = 6 ∧ ∃ A₁ ∈ extremalSets 103, ∃ A₂ ∈ extremalSets 103,
      A₁.card = 18 ∧ A₂.card = 19) ∧
    (ruzsaNumber 133 = 6 ∧ ∃ A₁ ∈ extremalSets 133, ∃ A₂ ∈ extremalSets 133,
      A₁.card = 21 ∧ A₂.card = 22) ∧
    (ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 19) ∧
    (ruzsaNumber 102 = 6 ∧ ∃ A ∈ extremalSets 102, A.card = 19) ∧
    (ruzsaNumber 104 = 6 ∧ ∃ A ∈ extremalSets 104, A.card = 19) ∧
    (ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 19) ∧
    (ruzsaNumber 107 = 6 ∧ ∃ A ∈ extremalSets 107, A.card = 19) ∧
    (ruzsaNumber 127 = 6 ∧ ∃ A ∈ extremalSets 127, A.card = 22) := by
  refine ⟨⟨ruzsaNumber_zero, extremalSets_zero⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    extremalSets_largestGap_above_half, extremalSets_even_proportion_cap_seven,
    ?_, ?_, gap_quarter_uniform, parity_uniform, extremalSets_largestGap_cap_seven,
    extremalSets_parity_cap_seven, extremalSets_thresholds_of_eventually_seven,
    ruzsa_103_two_sizes, ruzsa_133_two_sizes, ruzsa_101_size_19, ruzsa_102_size_19,
    ruzsa_104_size_19, ruzsa_105_size_19, ruzsa_107_size_19, ruzsa_127_size_22⟩
  · exact fun m => ⟨extremalSets_nonempty m, (isBounded_range m).ruzsaNumber_le⟩
  · exact fun _ _ hd hdm => ruzsaNumber_le_radix hd hdm
  · exact fun _ hm => ⟨six_le_ruzsaNumber hm, fun _ h => extremal_of_six hm h⟩
  · intro m r A h
    exact ⟨h.card_bounds, h.sqrt_bounds, h.twice_modulus_le, h.largestGap_bound,
      fun _ ha => ⟨h.gap_mem ha, fun _ ht => h.sigma_gap_bound ha ht⟩,
      h.translate, h.reflect, fun _ hx hxA => h.insert_iff hx hxA⟩
  · exact fun _ _ _ h hx hxA hd hc => extremalSets_different_card_of_insert h hx hxA hd hc
  · intro m r A h hm hev
    exact ⟨sum_sigma_even hm hev A, sum_sigma_odd hm hev A, h.parity_bounds hm hev,
      h.evenProportion_bound hm hev,
      fun _ hs hsev hr => h.parity_energy_window hm hev hs hsev hr,
      fun hr => ⟨h.parity_seven hm hev hr, h.evenProportion_seven hm hev hr⟩⟩
  · intro m r A h hm hr
    exact ⟨h.card_window_seven hm hr, fun _ hw hwm => h.gap_window hr hw hwm,
      fun _ ht => h.gap_scaled hm hr ht⟩
  · exact fun _ _ h _ hw hwG => h.gap_window_six hw hwG

end Arxiv.«2606.11069»

namespace Arxiv.«2606.11069»
open Finset

/-! ### Three parabolas with complementary discriminants -/
namespace Parabola
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem nonsquare_avoiding (hF : ringChar F ≠ 2) (hc : 8 ≤ Fintype.card F)
    (forbid : Finset F) (hf : forbid.card ≤ 3) :
    ∃ s : F, ¬IsSquare s ∧ s ∉ forbid := by
  classical
  obtain ⟨t, ht⟩ := FiniteField.exists_nonsquare hF
  have ht0 : t ≠ 0 := fun he => ht (he.symm ▸ IsSquare.zero)
  let N : Finset F := univ.filter fun x => ¬IsSquare x
  let S : Finset F := univ.filter fun x => IsSquare x
  have hs : S.card ≤ (insert 0 N).card := by
    apply card_le_card_of_injOn (fun x => t * x)
    · intro x hx
      rcases eq_or_ne x 0 with h | h
      · simp [h]
      apply mem_insert_of_mem
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun htx => ht ?_⟩
      have hh := htx.div (mem_filter.mp hx).2
      rwa [mul_div_cancel_right₀ _ h] at hh
    · exact (mul_right_injective₀ ht0).injOn
  have hsum : S.card + N.card = Fintype.card F :=
    (card_filter_add_card_filter_not (s := univ) IsSquare).trans card_univ
  have hi := card_insert_le (0 : F) N
  by_contra! h
  have hsub : N ⊆ forbid := fun x hx => h x (mem_filter.mp hx).2
  have := card_le_card hsub
  omega

theorem choose_parameter (hF : ringChar F ≠ 2) (hc : 8 ≤ Fintype.card F) :
    ∃ s : F, ¬IsSquare s ∧ s + 1 ≠ 0 ∧ s + 3 ≠ 0 ∧ 3 * s + 1 ≠ 0 := by
  have hsize : ({-1, -3, -(3 : F)⁻¹} : Finset F).card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  obtain ⟨s, hs, h⟩ := nonsquare_avoiding hF hc _ hsize
  simp only [mem_insert, mem_singleton, not_or] at h
  refine ⟨s, hs, fun he => h.1 (eq_neg_of_add_eq_zero_left he),
    fun he => h.2.1 (eq_neg_of_add_eq_zero_left he), ?_⟩
  intro he
  have h3 : (3 : F) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at he
    exact one_ne_zero he
  apply h.2.2
  apply mul_left_cancel₀ h3
  rw [mul_neg, mul_inv_cancel₀ h3]
  exact eq_neg_of_add_eq_zero_left he

private theorem square_choice (s z : F) (hs : ¬IsSquare s) :
    IsSquare z ∨ IsSquare (s * z) := by
  by_cases hz : IsSquare z
  · exact .inl hz
  right
  by_contra h
  have hx := quadraticChar_neg_one_iff_not_isSquare.mpr h
  rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hs,
    quadraticChar_neg_one_iff_not_isSquare.mpr hz] at hx
  norm_num at hx

def points (a b c : F) : Finset (F × F) :=
  univ.filter fun z => z.2 = a * z.1 ^ 2 ∨ z.2 = b * z.1 ^ 2 ∨ z.2 = c * z.1 ^ 2

def fiber (S : Finset (F × F)) (u v : F) : Finset (F × F) :=
  S.filter fun z => (u - z.1, v - z.2) ∈ S

private def part (a b u v : F) : Finset (F × F) :=
  (univ.filter (fun x : F => a * x ^ 2 + b * (u - x) ^ 2 = v)).image fun x => (x, a * x ^ 2)

private theorem in_part {a b u v : F} {z : F × F}
    (h₁ : z.2 = a * z.1 ^ 2) (h₂ : v - z.2 = b * (u - z.1) ^ 2) :
    z ∈ part a b u v := by
  refine mem_image.mpr ⟨z.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext rfl h₁.symm⟩
  rw [← h₂, ← h₁, add_sub_cancel]

omit [Fintype F] [DecidableEq F] in
private theorem disc_id (a b u v x : F) :
    ((a + b) * x - b * u) ^ 2 - ((a + b) * v - a * b * u ^ 2) =
      (a + b) * (a * x ^ 2 + b * (u - x) ^ 2 - v) := by ring

omit [Fintype F] [DecidableEq F] in
private theorem root_of_square {a b u v : F} (hab : a + b ≠ 0)
    (hd : IsSquare ((a + b) * v - a * b * u ^ 2)) :
    ∃ x, a * x ^ 2 + b * (u - x) ^ 2 = v := by
  obtain ⟨w, hw⟩ := hd
  let x := (w + b * u) / (a + b)
  have hx : (a + b) * x - b * u = w := by
    dsimp only [x]
    rw [mul_div_cancel₀ _ hab, add_sub_cancel_right]
  refine ⟨x, sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hab)⟩
  rw [← disc_id, hx, hw, sq, sub_self]

private theorem disc_of_mem {a b u v : F} {z : F × F} (h : z ∈ part a b u v) :
    IsSquare ((a + b) * v - a * b * u ^ 2) := by
  obtain ⟨x, hx, _⟩ := mem_image.mp h
  have hh := disc_id a b u v x
  rw [(mem_filter.mp hx).2, sub_self, mul_zero] at hh
  exact (sub_eq_zero.mp hh) ▸ IsSquare.sq _

private theorem part_le {a b : F} (hab : a + b ≠ 0) (u v : F) :
    (part a b u v).card ≤ 2 := by
  let R := univ.filter (fun x : F => a * x ^ 2 + b * (u - x) ^ 2 = v)
  let D x := (a + b) * x - b * u
  have he : ∀ x ∈ R, (D x) ^ 2 = (a + b) * v - a * b * u ^ 2 := by
    intro x hx
    apply sub_eq_zero.mp
    dsimp only [D]
    rw [disc_id, (mem_filter.mp hx).2, sub_self, mul_zero]
  apply card_image_le.trans
  rcases R.eq_empty_or_nonempty with hem | ⟨x, hx⟩
  · change R.card ≤ 2
    simp [hem]
  apply le_trans _ (card_le_two (a := D x) (b := -D x))
  apply card_le_card_of_injOn D
  · intro y hy
    simpa only [mem_coe, mem_insert, mem_singleton] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp ((he y hy).trans (he x hx).symm))
  · intro y _ z _ hyz
    exact mul_left_cancel₀ hab (sub_left_inj.mp hyz)

omit [Fintype F] [DecidableEq F] in
private theorem disc_aa (s u v : F) :
    (2 * s + 2 * s) * v - (2 * s) * (2 * s) * u ^ 2 =
      2 ^ 2 * (s * (v - s * u ^ 2)) := by ring

omit [Fintype F] [DecidableEq F] in
private theorem disc_bc (s u v : F) :
    (s * (s + 1) + (s + 1)) * v - (s * (s + 1)) * (s + 1) * u ^ 2 =
      (s + 1) ^ 2 * (v - s * u ^ 2) := by ring

theorem cover (s : F) (hs : ¬IsSquare s) (h₁ : s + 1 ≠ 0) (h₂ : (2 : F) ≠ 0)
    (u v : F) :
    (fiber (points (2 * s) (s * (s + 1)) (s + 1)) u v).Nonempty := by
  have hs0 : s ≠ 0 := fun he => hs (he.symm ▸ IsSquare.zero)
  rcases square_choice s (v - s * u ^ 2) hs with hz | hz
  · have hbc : s * (s + 1) + (s + 1) ≠ 0 := by
      rw [show s * (s + 1) + (s + 1) = (s + 1) ^ 2 by ring]
      exact pow_ne_zero _ h₁
    obtain ⟨x, hx⟩ := root_of_square (u := u) (v := v) hbc
      (by rw [disc_bc]; exact (IsSquare.sq _).mul hz)
    refine ⟨(x, s * (s + 1) * x ^ 2), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, .inr (.inl rfl)⟩,
       mem_filter.mpr ⟨mem_univ _, .inr (.inr ?_)⟩⟩⟩
    exact sub_eq_of_eq_add' hx.symm
  · have haa : 2 * s + 2 * s ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero h₂ (mul_ne_zero h₂ hs0)
    obtain ⟨x, hx⟩ := root_of_square (u := u) (v := v) haa
      (by rw [disc_aa]; exact (IsSquare.sq _).mul hz)
    refine ⟨(x, 2 * s * x ^ 2), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, .inl rfl⟩,
       mem_filter.mpr ⟨mem_univ _, .inl ?_⟩⟩⟩
    exact sub_eq_of_eq_add' hx.symm

private theorem part_zero_le {a b u v : F} (hab : a + b ≠ 0)
    (hd : (a + b) * v - a * b * u ^ 2 = 0) : (part a b u v).card ≤ 1 := by
  apply card_image_le.trans
  apply card_le_one.mpr
  have eqn (x : F) (hx : a * x ^ 2 + b * (u - x) ^ 2 = v) : (a + b) * x = b * u := by
    have hh := disc_id a b u v x
    rw [hx, sub_self, mul_zero, hd, sub_zero, sq_eq_zero_iff, sub_eq_zero] at hh
    exact hh
  intro x hx y hy
  exact mul_left_cancel₀ hab ((eqn x (mem_filter.mp hx).2).trans (eqn y (mem_filter.mp hy).2).symm)

omit [Fintype F] [DecidableEq F] in
private theorem strip_sq {x y : F} (hx : x ≠ 0) (h : IsSquare (x ^ 2 * y)) : IsSquare y := by
  have hh := h.div (IsSquare.sq x)
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero 2 hx)] at hh

private theorem complementary_sum (s u v : F) (hs : ¬IsSquare s) (h₁ : s + 1 ≠ 0)
    (h₂ : (2 : F) ≠ 0) (haa : 2 * s + 2 * s ≠ 0) (hbc : s * (s + 1) + (s + 1) ≠ 0) :
    let a := 2 * s
    let b := s * (s + 1)
    let c := s + 1
    (part a a u v).card + (part b c u v).card + (part c b u v).card ≤ 4 := by
  dsimp only
  have hcb := (add_comm _ _).trans_ne hbc
  have hdc := disc_bc s u v
  have hcd : (s + 1 + s * (s + 1)) * v - (s + 1) * (s * (s + 1)) * u ^ 2 =
      (s + 1) ^ 2 * (v - s * u ^ 2) := by ring
  have hda := disc_aa s u v
  by_cases hz : v - s * u ^ 2 = 0
  · rw [hz, mul_zero, mul_zero] at hda
    rw [hz, mul_zero] at hdc hcd
    have := part_zero_le haa hda
    have := part_zero_le hbc hdc
    have := part_zero_le hcb hcd
    omega
  by_cases hq : IsSquare (v - s * u ^ 2)
  · have hem : part (2 * s) (2 * s) u v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z h
      have hsq := disc_of_mem h
      rw [hda] at hsq
      have hdiv := (strip_sq h₂ hsq).div hq
      apply hs
      rwa [mul_div_cancel_right₀ _ hz] at hdiv
    rw [hem, card_empty]
    have := part_le hbc u v
    have := part_le hcb u v
    omega
  · have hem {x y : F} (he : (x + y) * v - x * y * u ^ 2 = (s + 1) ^ 2 * (v - s * u ^ 2)) :
        part x y u v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z h
      have hsq := disc_of_mem h
      rw [he] at hsq
      exact hq (strip_sq h₁ hsq)
    rw [hem hdc, hem hcd, card_empty]
    have := part_le haa u v
    omega

private theorem split_fiber (a b c u v : F) :
    (fiber (points a b c) u v).card ≤
      (part a a u v).card + (part a b u v).card + (part a c u v).card +
      ((part b a u v).card + (part b b u v).card + (part b c u v).card) +
      ((part c a u v).card + (part c b u v).card + (part c c u v).card) := by
  let row (d : F) := part d a u v ∪ part d b u v ∪ part d c u v
  have hrow (d : F) : (row d).card ≤
      (part d a u v).card + (part d b u v).card + (part d c u v).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hmem {z : F × F} (hz : (u - z.1, v - z.2) ∈ points a b c) {d : F}
      (hd : z.2 = d * z.1 ^ 2) : z ∈ row d := by
    rcases (mem_filter.mp hz).2 with ha | hb | hc
    · exact mem_union_left _ (mem_union_left _ (in_part hd ha))
    · exact mem_union_left _ (mem_union_right _ (in_part hd hb))
    · exact mem_union_right _ (in_part hd hc)
  have hsub : fiber (points a b c) u v ⊆ row a ∪ row b ∪ row c := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := mem_filter.mp hz
    rcases (mem_filter.mp hz₁).2 with ha | hb | hc
    · exact mem_union_left _ (mem_union_left _ (hmem hz₂ ha))
    · exact mem_union_left _ (mem_union_right _ (hmem hz₂ hb))
    · exact mem_union_right _ (hmem hz₂ hc)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hrow a) (hrow b))) (hrow c)))

/-- Three complementary ordered graph pairs cost at most four solutions together.
The other six ordered pairs cost at most two solutions apiece. -/
theorem grid_exists (hF : ringChar F ≠ 2) (h₂ : (2 : F) ≠ 0) (hc : 8 ≤ Fintype.card F) :
    ∃ S : Finset (F × F), ∀ u v : F, (fiber S u v).Nonempty ∧ (fiber S u v).card ≤ 16 := by
  obtain ⟨s, hs, h₁, h₃, h₄⟩ := choose_parameter hF hc
  refine ⟨points (2 * s) (s * (s + 1)) (s + 1), fun u v => ⟨cover s hs h₁ h₂ u v, ?_⟩⟩
  let a := 2 * s
  let b := s * (s + 1)
  let c := s + 1
  have hs0 : s ≠ 0 := fun he => hs (he.symm ▸ IsSquare.zero)
  have haa : a + a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h₂ (mul_ne_zero h₂ hs0)
  have hbb : b + b ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h₂ (mul_ne_zero hs0 h₁)
  have hcc : c + c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h₂ h₁
  have hab : a + b ≠ 0 := by
    rw [show a + b = s * (s + 3) by dsimp [a, b]; ring]
    exact mul_ne_zero hs0 h₃
  have hac : a + c ≠ 0 := by
    rw [show a + c = 3 * s + 1 by dsimp [a, c]; ring]
    exact h₄
  have hbc : b + c ≠ 0 := by
    rw [show b + c = (s + 1) ^ 2 by dsimp [b, c]; ring]
    exact pow_ne_zero _ h₁
  apply (split_fiber a b c u v).trans
  have hm : (part a a u v).card + (part b c u v).card + (part c b u v).card ≤ 4 :=
    complementary_sum s u v hs h₁ h₂ haa hbc
  have hba : b + a ≠ 0 := (add_comm _ _).trans_ne hab
  have hca : c + a ≠ 0 := (add_comm _ _).trans_ne hac
  have := part_le hab u v
  have := part_le hba u v
  have := part_le hac u v
  have := part_le hca u v
  have := part_le hbb u v
  have := part_le hcc u v
  omega

end Parabola
end Arxiv.«2606.11069»

namespace Arxiv.«2606.11069»
open Finset

namespace Parabola

variable {p d t n : ℕ}

def coordinates (p d i : ℕ) : ZMod p × ZMod p := (↑(i % d), ↑(i / d))

private theorem code_mem {x y : ℕ} (hd : 0 < d) (hx : x < d) (hy : y < p) :
    x + d * y < d * p ∧ coordinates p d (x + d * y) = (↑x, ↑y) := by
  constructor
  · calc
      _ < d + d * y := Nat.add_lt_add_right hx _
      _ = d * (y + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hy
  · simp only [coordinates, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hx, zero_add]

/-- Once the integer low-digit sum t is fixed, the remaining congruence
is exactly an equation over the high digit, including the carry t / d. -/
private theorem carry_iff (hd : 0 < d) (ht : t % d = n % d) (x y : ℕ) :
    t + d * (x + y) ≡ n [MOD d * p] ↔
      (x : ZMod p) + y = (↑(n / d) : ZMod p) - ↑(t / d) := by
  have he : t + d * (x + y) = n % d + d * (t / d + (x + y)) := by
    rw [← ht, mul_add d (t / d), ← add_assoc, Nat.mod_add_div]
  have he' : n % d + d * (n / d) = n := Nat.mod_add_div n d
  rw [he, eq_sub_iff_add_eq, add_comm ((x : ZMod p) + y), ← Nat.cast_add, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    apply Nat.ModEq.add_left_cancel' (n % d)
    rwa [he']
  · intro h
    have hh := (h.mul_left' d).add_left (n % d)
    rwa [he'] at hh

theorem grid_lift {S : Finset (ZMod p × ZMod p)} [Fact p.Prime]
    (hs : ∀ u v : ZMod p, (fiber S u v).Nonempty ∧ (fiber S u v).card ≤ 16) :
    ∃ A, IsBounded (2 * p * p) 48 A := by
  let d := 2 * p
  let A := (range (d * p)).filter (fun i => coordinates p d i ∈ S)
  have hp : 0 < p := NeZero.pos p
  have hd : 0 < d := by dsimp [d]; omega
  have hdp : p ≤ d := by dsimp [d]; omega
  have hsize : p + d / 2 = d := by dsimp [d]; omega
  refine ⟨A, filter_subset _ _, ?_⟩
  change ∀ n < d * p, 1 ≤ sigma (d * p) A n ∧ sigma (d * p) A n ≤ 48
  intro n hn
  constructor
  · obtain ⟨t, ht, ht', htn⟩ := Lift.representative hp hdp (Nat.mod_lt n hd)
    let v : ZMod p := (↑(n / d) : ZMod p) - ↑(t / d)
    obtain ⟨⟨x, y⟩, hz⟩ := (hs (↑t) v).1
    obtain ⟨hxy, hzw⟩ := mem_filter.mp hz
    let z := (↑t : ZMod p) - x
    let w := v - y
    have hsum : x.val + z.val ≡ t [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      exact add_sub_cancel _ _
    obtain ⟨a, b, ha, hb, hab, hax, hbz⟩ := Lift.lift_pair hp ht ht' hsum
    rw [hsize] at ha hb
    have hxa : (a : ZMod p) = x :=
      ((ZMod.natCast_eq_natCast_iff ..).mpr hax).trans (ZMod.natCast_zmod_val x)
    have hzb : (b : ZMod p) = z :=
      ((ZMod.natCast_eq_natCast_iff ..).mpr hbz).trans (ZMod.natCast_zmod_val z)
    obtain ⟨h₁, hc₁⟩ := code_mem hd ha (ZMod.val_lt y)
    obtain ⟨h₂, hc₂⟩ := code_mem hd hb (ZMod.val_lt w)
    rw [hxa, ZMod.natCast_zmod_val] at hc₁
    rw [hzb, ZMod.natCast_zmod_val] at hc₂
    have ha' : a + d * y.val ∈ A := mem_filter.mpr ⟨mem_range.mpr h₁, hc₁.symm ▸ hxy⟩
    have hb' : b + d * w.val ∈ A := mem_filter.mpr ⟨mem_range.mpr h₂, by rw [hc₂]; exact hzw⟩
    apply card_pos.mpr
    refine ⟨(a + d * y.val, b + d * w.val), mem_filter.mpr ⟨mem_product.mpr ⟨ha', hb'⟩, ?_⟩⟩
    have he : t + d * (y.val + w.val) ≡ n [MOD d * p] := by
      apply (carry_iff hd htn _ _).mpr
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact add_sub_cancel _ _
    change (a + d * y.val + (b + d * w.val)) % (d * p) = n
    rw [add_add_add_comm, hab, ← mul_add]
    exact Eq.trans he (Nat.mod_eq_of_lt hn)
  · let P := (A ×ˢ A).filter fun z => (z.1 + z.2) % (d * p) = n
    have hxy : ∀ z ∈ P, z.1 % d < p + d / 2 ∧ z.2 % d < p + d / 2 ∧
        (z.1 % d + z.2 % d) % d = n % d := by
      intro z hz
      rw [hsize]
      have h₀ := (mem_filter.mp hz).2
      exact ⟨Nat.mod_lt _ hd, Nat.mod_lt _ hd, (Nat.add_mod _ _ _).symm.trans
        (Nat.ModEq.of_dvd (dvd_mul_right d p) (show z.1 + z.2 ≡ n [MOD d * p] from
          Eq.trans h₀ (Nat.mod_eq_of_lt hn).symm))⟩
    have hc : (if 2 * p ≤ d then 3 else 4) * 16 = 48 := by simp [d]
    change P.card ≤ 48
    rw [← hc]
    refine Lift.count P (fun z => z.1 % d) (fun z => z.2 % d) hdp
      (by dsimp [d]; omega) (Nat.mod_lt n hd) hxy ?_
    intro t lo
    let v : ZMod p := (↑(n / d) : ZMod p) - ↑(t / d)
    apply le_trans _ (hs (↑t) v).2
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => coordinates p d z.1)
    · rintro ⟨a, b⟩ hz
      obtain ⟨hz₁, ht, _⟩ := mem_filter.mp hz
      obtain ⟨hz₂, he⟩ := mem_filter.mp hz₁
      obtain ⟨ha, hb⟩ := mem_product.mp hz₂
      have htn : t % d = n % d := by rw [← ht]; exact (hxy _ hz₁).2.2
      change a % d + b % d = t at ht
      have hsum : t + d * (a / d + b / d) ≡ n [MOD d * p] := by
        rw [← ht, mul_add, add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div]
        exact Eq.trans he (Nat.mod_eq_of_lt hn).symm
      have hw : (↑(a / d) : ZMod p) + ↑(b / d) = v := (carry_iff hd htn _ _).mp hsum
      have hu : (↑(a % d) : ZMod p) + ↑(b % d) = t := by rw [← Nat.cast_add, ht]
      refine mem_filter.mpr ⟨(mem_filter.mp ha).2, ?_⟩
      change ((t : ZMod p) - ↑(a % d), v - ↑(a / d)) ∈ S
      rw [← hu, ← hw, add_sub_cancel_left, add_sub_cancel_left]
      exact (mem_filter.mp hb).2
    · rintro ⟨a, b⟩ hz ⟨c, e⟩ hw he
      obtain ⟨hz₁, _, ha, ha'⟩ := mem_filter.mp hz
      obtain ⟨hw₁, _, hc', hc''⟩ := mem_filter.mp hw
      obtain ⟨hz₂, hz₃⟩ := mem_filter.mp hz₁
      obtain ⟨hw₂, hw₃⟩ := mem_filter.mp hw₁
      have hbnd : ∀ i ∈ A, i < d * p := fun _ hi => mem_range.mp (mem_filter.mp hi).1
      have hdiv : ∀ i ∈ A, i / d < p := fun i hi =>
        (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hbnd i hi)
      have hr : a % d ≡ c % d [MOD p] :=
        (ZMod.natCast_eq_natCast_iff ..).mp (congrArg Prod.fst he)
      have hq : a / d ≡ c / d [MOD p] :=
        (ZMod.natCast_eq_natCast_iff ..).mp (congrArg Prod.snd he)
      change lo ≤ a % d at ha
      change a % d < lo + p at ha'
      change lo ≤ c % d at hc'
      change c % d < lo + p at hc''
      have hr' := le_antisymm (hr.le_of_lt_add (by omega)) (hr.symm.le_of_lt_add (by omega))
      have hq' := hq.eq_of_lt_of_lt (hdiv a (mem_product.mp hz₂).1) (hdiv c (mem_product.mp hw₂).1)
      have hac : a = c := by
        calc
          _ = a % d + d * (a / d) := (Nat.mod_add_div _ _).symm
          _ = c := by rw [hr', hq', Nat.mod_add_div]
      have hmod : a + b ≡ c + e [MOD d * p] := Eq.trans hz₃ (Eq.symm hw₃)
      rw [← hac] at hmod
      exact Prod.ext hac ((Nat.ModEq.add_left_cancel' _ hmod).eq_of_lt_of_lt
        (hbnd b (mem_product.mp hz₂).2) (hbnd e (mem_product.mp hw₂).2))

end Parabola

theorem ruzsaNumber_twice_prime_sq {p : ℕ} (hp : p.Prime) (hp8 : 8 ≤ p) :
    ruzsaNumber (2 * p * p) ≤ 48 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) h)
  have hc : 8 ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  obtain ⟨_, hs⟩ := Parabola.grid_exists hF h₂ hc
  obtain ⟨_, hA⟩ := Parabola.grid_lift hs
  exact hA.ruzsaNumber_le

end Arxiv.«2606.11069»

namespace Arxiv.«2606.11069»
open Finset
variable {m p : ℕ}

theorem ruzsaNumber_prime_interval (hp : p.Prime) (hp8 : 8 ≤ p)
    (h₁ : 2 * p * p ≤ m) (h₂ : m ≤ 8 * p * p) :
    ruzsaNumber m ≤ if 4 * p * p ≤ m then 144 else 192 := by
  have hq : 0 < 2 * p * p := by have := hp.pos; positivity
  have hc := ruzsaNumber_comparison hq h₁ (by linarith only [h₂])
  have hb := ruzsaNumber_twice_prime_sq hp hp8
  rw [show 2 * (2 * p * p) = 4 * p * p by ring] at hc
  split <;> rename_i h <;> simp only [h, ite_true, ite_false] at hc <;> omega

/-- An explicit unconditional bound at every modulus, including zero.
Bertrand's postulate suffices because the comparison interval has ratio four. -/
theorem ruzsaNumber_le_192 (m : ℕ) : ruzsaNumber m ≤ 192 := by
  by_cases h : m < 512
  · by_cases hm : m < 23
    · exact (isBounded_range m).ruzsaNumber_le.trans (by omega)
    · exact (ruzsaNumber_le_radix (d := 23) (by decide) (by omega : 23 ≤ m)).trans (by omega)
  let N := Nat.sqrt (m / 8)
  have hN : 8 ≤ N := Nat.le_sqrt.mpr (by omega)
  obtain ⟨p, hp, hpN, hNp⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have hlow : 2 * p * p ≤ m := by
    have hsq : N * N ≤ m / 8 := Nat.sqrt_le _
    have hmul := Nat.mul_le_mul hNp hNp
    linarith only [hmul, show 8 * (N * N) ≤ m by omega]
  have hhigh : m ≤ 8 * p * p := by
    have hsq : m / 8 < N.succ * N.succ := Nat.lt_succ_sqrt _
    have hmul := hsq.trans_le (Nat.mul_le_mul hpN hpN)
    rw [mul_assoc]
    omega
  exact (ruzsaNumber_prime_interval hp (by omega) hlow hhigh).trans (by split <;> decide)

/-- In particular the extremal family is always inhabited by a uniformly
bounded basis, and every member has order at most the square root bound. -/
theorem extremalSets_uniform_cap {A : Finset ℕ} (h : A ∈ extremalSets m) :
    IsBounded m 192 A ∧ A.card ^ 2 ≤ 192 * m ∧
      (0 < m → Even m → |evenProportion A - 1 / 2| ≤ Real.sqrt (95 / 388)) := by
  change IsBounded m (ruzsaNumber m) A at h
  have hb : IsBounded m 192 A :=
    ⟨h.1, fun n hn => ⟨(h.2 n hn).1, (h.2 n hn).2.trans (ruzsaNumber_le_192 m)⟩⟩
  refine ⟨hb, hb.card_bounds.2, fun hm hev => ?_⟩
  have he := hb.evenProportion_bound hm hev
  norm_num at he ⊢
  exact he
end Arxiv.«2606.11069»

namespace Arxiv.«2606.11069»
theorem ruzsa_cap_round4 : ∀ m : ℕ, ruzsaNumber m ≤ 192 :=
  ruzsaNumber_le_192
end Arxiv.«2606.11069»

namespace Arxiv.«2606.11069»
theorem extremalSets_gap_cap_192 {m : ℕ} {A : Finset ℕ}
    (h : A ∈ extremalSets m) (hm : 0 < m) :
    (largestGap m A : ℝ) / m ≤ 1 / 2 + 1 / (2 * m : ℝ) := by
  change IsBounded m (ruzsaNumber m) A at h
  exact h.gap_ratio hm

/-- A uniform cap `C` gives the corresponding parity-bias estimate for every
extremal set.  This is the corollary that would become unconditional once a
uniform cap below 192 is established. -/
theorem parity_corollary_of_uniform_cap (C : ℕ)
    (hcap : ∀ m : ℕ, ruzsaNumber m ≤ C)
    {m : ℕ} {A : Finset ℕ} (hA : A ∈ extremalSets m)
    (hm : 0 < m) (hev : Even m) :
    |evenProportion A - 1 / 2| ≤
      Real.sqrt (((C : ℝ) - 2) / (4 * (C + 2))) := by
  change IsBounded m (ruzsaNumber m) A at hA
  have hb : IsBounded m C A :=
    ⟨hA.1, fun n hn =>
      ⟨(hA.2 n hn).1, (hA.2 n hn).2.trans (hcap m)⟩⟩
  exact hb.evenProportion_bound hm hev

/-- The proposed `C = 144` improvement specializes the preceding corollary. -/
theorem parity_corollary_cap144
    (hcap : ∀ m : ℕ, ruzsaNumber m ≤ 144)
    (_ : hcap 0 = hcap 0)
    {m : ℕ} {A : Finset ℕ}
    (_ : A ∈ extremalSets m) (_ : 0 < m) (_ : Even m) :
    |evenProportion A - 1 / 2| ≤
      Real.sqrt (((144 : ℝ) - 2) / (4 * (144 + 2))) := by
  rename_i hA hm hev
  exact parity_corollary_of_uniform_cap 144 hcap hA hm hev

end Arxiv.«2606.11069»

namespace Arxiv.«2606.11069»

/-- The radix basis gives the proposed cap throughout the explicit finite range
where a fixed radix `72` is enough.  The remaining large-modulus step would
require a prime in an interval narrower than Bertrand's ratio-two interval. -/
theorem ruzsaNumber_le_144_small (m : ℕ) (hm : m ≤ 5184) :
    ruzsaNumber m ≤ 144 := by
  by_cases h23 : m < 23
  · exact (isBounded_range m).ruzsaNumber_le.trans (by omega)
  by_cases h72 : m < 72
  · have hd : 0 < 23 := by norm_num
    have hdm : 23 ≤ m := by omega
    have h := ruzsaNumber_le_radix (m := m) (d := 23) hd hdm
    apply h.trans
    have : (m - 1) / 23 ≤ 3 := by omega
    omega
  have hd : 0 < 72 := by norm_num
  have hdm : 72 ≤ m := by omega
  have h := ruzsaNumber_le_radix (m := m) (d := 72) hd hdm
  apply h.trans
  have : (m - 1) / 72 ≤ 71 := by omega
  omega

end Arxiv.«2606.11069»

namespace Arxiv.«2606.11069»

/-- A checked prime ladder extends the 144 cap through the finite range used by
Round 9's proposed asymptotic reduction. -/
theorem ruzsaNumber_le_144_ladder (m : ℕ) (hm : m ≤ 100000) :
    ruzsaNumber m ≤ 144 := by
  by_cases hsmall : m ≤ 5184
  · exact ruzsaNumber_le_144_small m hsmall
  by_cases h29 : m ≤ 6728
  · have h := ruzsaNumber_prime_interval (m := m) (p := 29) (by norm_num) (by norm_num)
      (by omega) (by omega)
    simpa only [show 4 * 29 * 29 ≤ m by omega, ite_true] using h
  by_cases h37 : m ≤ 10952
  · have h := ruzsaNumber_prime_interval (m := m) (p := 37) (by norm_num) (by norm_num)
      (by omega) (by omega)
    simpa only [show 4 * 37 * 37 ≤ m by omega, ite_true] using h
  by_cases h47 : m ≤ 17672
  · have h := ruzsaNumber_prime_interval (m := m) (p := 47) (by norm_num) (by norm_num)
      (by omega) (by omega)
    simpa only [show 4 * 47 * 47 ≤ m by omega, ite_true] using h
  by_cases h61 : m ≤ 29768
  · have h := ruzsaNumber_prime_interval (m := m) (p := 61) (by norm_num) (by norm_num)
      (by omega) (by omega)
    simpa only [show 4 * 61 * 61 ≤ m by omega, ite_true] using h
  by_cases h79 : m ≤ 49928
  · have h := ruzsaNumber_prime_interval (m := m) (p := 79) (by norm_num) (by norm_num)
      (by omega) (by omega)
    simpa only [show 4 * 79 * 79 ≤ m by omega, ite_true] using h
  by_cases h103 : m ≤ 84872
  · have h := ruzsaNumber_prime_interval (m := m) (p := 103) (by norm_num) (by norm_num)
      (by omega) (by omega)
    simpa only [show 4 * 103 * 103 ≤ m by omega, ite_true] using h
  have h := ruzsaNumber_prime_interval (m := m) (p := 137) (by norm_num) (by norm_num)
    (by omega) (by omega)
  simpa only [show 4 * 137 * 137 ≤ m by omega, ite_true] using h

end Arxiv.«2606.11069»

namespace Arxiv.«2606.11069»

/-- The gap estimate is independent of the numerical cap, so it is available
with the proposed 144 label for every extremal set. -/
theorem extremalSets_gap_cap_144 {m : ℕ} {A : Finset ℕ}
    (h : A ∈ extremalSets m) (hm : 0 < m) :
    (largestGap m A : ℝ) / m ≤ 1 / 2 + 1 / (2 * m : ℝ) := by
  change IsBounded m (ruzsaNumber m) A at h
  exact h.gap_ratio hm

/-- The 144 parity estimate is verified unconditionally through the finite
prime ladder range. -/
theorem extremalSets_even_proportion_144_ladder {m : ℕ} {A : Finset ℕ}
    (h : A ∈ extremalSets m) (hm : 0 < m) (hev : Even m) (hm100k : m ≤ 100000) :
    |evenProportion A - 1 / 2| ≤ Real.sqrt (71 / 292) := by
  change IsBounded m (ruzsaNumber m) A at h
  have hb : IsBounded m 144 A :=
    ⟨h.1, fun n hn =>
      ⟨(h.2 n hn).1, (h.2 n hn).2.trans (ruzsaNumber_le_144_ladder m hm100k)⟩⟩
  have he := hb.evenProportion_bound hm hev
  norm_num at he ⊢
  exact he

end Arxiv.«2606.11069»
