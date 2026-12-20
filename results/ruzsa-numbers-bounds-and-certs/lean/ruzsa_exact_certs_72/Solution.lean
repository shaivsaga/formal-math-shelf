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

theorem sum_sigma (hm : 0 < m) (A : Finset ℕ) :
    ∑ n ∈ range m, sigma m A n = A.card ^ 2 := by
  rw [sq, ← card_product]
  exact (card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => (p.1 + p.2) % m)
    (s := A ×ˢ A) (t := range m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))).symm

/-! ### Additive energy at nonzero differences -/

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

theorem sum_delta (hm : 0 < m) (A : Finset ℕ) :
    ∑ n ∈ range m, delta m A n = A.card ^ 2 := by
  rw [sq, ← card_product]
  exact (card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => (p.1 + (m - p.2)) % m)
    (s := A ×ˢ A) (t := range m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))).symm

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

/-! ### Full round-five exact cap-6 frontier -/

theorem cert_r5_000_46_12 :
    ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 12 := by
  exact certified_six 46
    [0, 1, 2, 3, 6, 12, 15, 19, 23, 37, 41, 42]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_001_46_13 :
    ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 13 := by
  exact certified_six 46
    [0, 1, 2, 3, 5, 11, 12, 16, 18, 19, 23, 28, 43]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_002_46_14 :
    ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 14 := by
  exact certified_six 46
    [0, 1, 2, 3, 5, 11, 12, 17, 20, 24, 25, 28, 30, 42]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_003_47_12 :
    ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 12 := by
  exact certified_six 47
    [0, 1, 2, 4, 9, 10, 15, 17, 22, 23, 27, 41]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_004_47_13 :
    ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 13 := by
  exact certified_six 47
    [0, 1, 2, 3, 4, 7, 14, 15, 18, 20, 24, 39, 42]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_005_47_14 :
    ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 14 := by
  exact certified_six 47
    [0, 1, 2, 3, 7, 9, 11, 14, 17, 19, 22, 23, 37, 41]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_006_48_12 :
    ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 12 := by
  exact certified_six 48
    [0, 1, 2, 4, 7, 22, 25, 30, 33, 39, 42, 43]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_007_48_13 :
    ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 13 := by
  exact certified_six 48
    [0, 1, 2, 3, 5, 8, 17, 26, 30, 31, 37, 41, 43]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_008_48_14 :
    ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 14 := by
  exact certified_six 48
    [0, 1, 2, 3, 5, 8, 12, 18, 23, 29, 33, 35, 37, 42]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_009_49_12 :
    ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 12 := by
  exact certified_six 49
    [0, 1, 2, 4, 12, 13, 17, 19, 27, 29, 42, 43]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_010_49_13 :
    ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 13 := by
  exact certified_six 49
    [0, 1, 2, 3, 4, 6, 12, 19, 30, 31, 33, 44, 45]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_011_49_14 :
    ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 14 := by
  exact certified_six 49
    [0, 1, 2, 3, 7, 14, 16, 18, 24, 26, 31, 40, 43, 44]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_012_50_12 :
    ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 12 := by
  exact certified_six 50
    [0, 1, 2, 3, 7, 19, 24, 28, 34, 39, 41, 42]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_013_50_13 :
    ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 13 := by
  exact certified_six 50
    [0, 1, 2, 4, 5, 13, 19, 20, 26, 29, 33, 41, 43]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_014_50_14 :
    ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 14 := by
  exact certified_six 50
    [0, 1, 2, 3, 6, 10, 15, 18, 24, 29, 31, 40, 41, 44]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_015_51_12 :
    ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 12 := by
  exact certified_six 51
    [0, 1, 2, 5, 8, 12, 18, 33, 38, 39, 40, 44]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_016_51_13 :
    ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 13 := by
  exact certified_six 51
    [0, 1, 2, 3, 6, 8, 13, 19, 28, 33, 34, 41, 42]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_017_51_14 :
    ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 14 := by
  exact certified_six 51
    [0, 1, 2, 3, 5, 7, 11, 15, 27, 33, 34, 37, 42, 45]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_018_52_12 :
    ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 12 := by
  exact certified_six 52
    [0, 1, 2, 4, 7, 19, 27, 32, 35, 41, 42, 46]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_019_52_13 :
    ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 13 := by
  exact certified_six 52
    [0, 1, 2, 3, 7, 8, 12, 15, 25, 28, 34, 36, 45]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_020_52_14 :
    ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 14 := by
  exact certified_six 52
    [0, 1, 2, 3, 4, 7, 12, 16, 22, 29, 32, 33, 41, 46]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_021_53_13 :
    ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 13 := by
  exact certified_six 53
    [0, 1, 2, 5, 6, 8, 17, 18, 25, 31, 41, 43, 50]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_022_53_14 :
    ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 14 := by
  exact certified_six 53
    [0, 1, 2, 3, 5, 7, 10, 13, 21, 27, 34, 38, 39, 43]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_023_53_15 :
    ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 15 := by
  exact certified_six 53
    [0, 1, 2, 3, 5, 12, 13, 17, 28, 31, 32, 35, 37, 41, 48]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_024_54_13 :
    ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 13 := by
  exact certified_six 54
    [0, 1, 2, 3, 7, 14, 24, 28, 29, 37, 38, 44, 49]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_025_54_14 :
    ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 14 := by
  exact certified_six 54
    [0, 1, 2, 3, 6, 7, 14, 17, 23, 25, 30, 34, 38, 42]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_026_54_15 :
    ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 15 := by
  exact certified_six 54
    [0, 1, 2, 4, 5, 12, 22, 28, 29, 35, 37, 40, 42, 50, 51]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_027_55_13 :
    ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 13 := by
  exact certified_six 55
    [0, 1, 2, 5, 7, 13, 15, 16, 18, 22, 45, 48, 49]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_028_55_14 :
    ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 14 := by
  exact certified_six 55
    [0, 1, 2, 4, 11, 13, 14, 23, 29, 31, 36, 37, 38, 51]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_029_55_15 :
    ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 15 := by
  exact certified_six 55
    [0, 1, 2, 3, 5, 9, 15, 19, 20, 22, 26, 27, 31, 34, 47]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_030_56_13 :
    ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 13 := by
  exact certified_six 56
    [0, 1, 2, 4, 11, 12, 17, 25, 29, 36, 38, 41, 50]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_031_56_14 :
    ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 14 := by
  exact certified_six 56
    [0, 1, 2, 3, 5, 10, 11, 17, 25, 28, 36, 39, 40, 52]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_032_56_15 :
    ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 15 := by
  exact certified_six 56
    [0, 1, 2, 3, 5, 9, 10, 12, 26, 28, 33, 39, 43, 44, 53]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_033_57_13 :
    ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 13 := by
  exact certified_six 57
    [0, 1, 2, 6, 14, 15, 18, 20, 21, 24, 31, 50, 52]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_034_57_14 :
    ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 14 := by
  exact certified_six 57
    [0, 1, 2, 3, 7, 9, 17, 20, 21, 26, 29, 36, 48, 53]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_035_57_15 :
    ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 15 := by
  exact certified_six 57
    [0, 1, 2, 3, 6, 14, 16, 24, 33, 35, 39, 40, 44, 51, 52]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_036_58_13 :
    ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 13 := by
  exact certified_six 58
    [0, 1, 2, 5, 10, 12, 18, 21, 25, 27, 28, 39, 46]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_037_58_14 :
    ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 14 := by
  exact certified_six 58
    [0, 1, 2, 4, 7, 8, 17, 20, 22, 26, 28, 31, 33, 45]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_038_58_15 :
    ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 15 := by
  exact certified_six 58
    [0, 1, 2, 3, 5, 8, 9, 13, 20, 34, 36, 41, 44, 45, 50]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_039_59_13 :
    ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 13 := by
  exact certified_six 59
    [0, 1, 2, 5, 13, 19, 20, 22, 23, 27, 28, 29, 48]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_040_59_14 :
    ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 14 := by
  exact certified_six 59
    [0, 1, 2, 3, 5, 12, 16, 35, 40, 41, 44, 46, 49, 52]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_041_59_15 :
    ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 15 := by
  exact certified_six 59
    [0, 1, 2, 3, 5, 7, 12, 27, 33, 35, 41, 44, 45, 48, 51]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_042_60_13 :
    ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 13 := by
  exact certified_six 60
    [0, 1, 2, 7, 10, 11, 27, 33, 38, 40, 45, 46, 48]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_043_60_14 :
    ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 14 := by
  exact certified_six 60
    [0, 1, 2, 5, 16, 18, 22, 24, 25, 33, 34, 37, 51, 54]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_044_60_15 :
    ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 15 := by
  exact certified_six 60
    [0, 1, 2, 3, 4, 7, 14, 15, 17, 23, 32, 36, 38, 52, 56]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_045_61_14 :
    ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 14 := by
  exact certified_six 61
    [0, 1, 2, 3, 5, 9, 14, 20, 21, 24, 29, 31, 37, 54]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_046_61_15 :
    ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 15 := by
  exact certified_six 61
    [0, 1, 2, 4, 7, 11, 23, 24, 28, 29, 31, 40, 49, 53, 55]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_047_61_16 :
    ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 16 := by
  exact certified_six 61
    [0, 1, 2, 3, 8, 11, 19, 20, 23, 24, 26, 30, 34, 36, 50, 55]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_048_62_14 :
    ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 14 := by
  exact certified_six 62
    [0, 1, 2, 3, 7, 11, 17, 24, 29, 30, 32, 50, 53, 54]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_049_62_15 :
    ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 15 := by
  exact certified_six 62
    [0, 1, 2, 3, 5, 11, 14, 15, 20, 33, 37, 40, 49, 54, 56]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_050_62_16 :
    ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 16 := by
  exact certified_six 62
    [0, 1, 2, 3, 5, 7, 10, 13, 14, 32, 36, 38, 46, 47, 51, 53]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_051_63_14 :
    ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 14 := by
  exact certified_six 63
    [0, 1, 2, 4, 5, 9, 11, 16, 24, 29, 35, 41, 45, 51]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_052_63_15 :
    ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 15 := by
  exact certified_six 63
    [0, 1, 2, 3, 7, 8, 17, 21, 23, 25, 28, 37, 52, 53, 55]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_053_63_16 :
    ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 16 := by
  exact certified_six 63
    [0, 1, 2, 3, 8, 9, 12, 18, 20, 27, 30, 31, 41, 44, 46, 50]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_054_64_14 :
    ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 14 := by
  exact certified_six 64
    [0, 1, 2, 4, 5, 11, 18, 21, 23, 26, 33, 52, 55, 57]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_055_64_15 :
    ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 15 := by
  exact certified_six 64
    [0, 1, 2, 3, 5, 8, 18, 22, 24, 27, 28, 35, 39, 41, 57]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_056_64_16 :
    ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 16 := by
  exact certified_six 64
    [0, 1, 2, 4, 7, 9, 16, 21, 22, 25, 32, 39, 49, 54, 58, 60]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_057_65_14 :
    ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 14 := by
  exact certified_six 65
    [0, 1, 2, 6, 8, 9, 17, 21, 23, 27, 30, 32, 35, 55]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_058_65_15 :
    ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 15 := by
  exact certified_six 65
    [0, 1, 2, 3, 8, 11, 12, 25, 27, 30, 32, 41, 45, 51, 58]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_059_65_16 :
    ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 16 := by
  exact certified_six 65
    [0, 1, 2, 3, 5, 11, 15, 16, 23, 37, 40, 43, 47, 49, 53, 61]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_060_66_14 :
    ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 14 := by
  exact certified_six 66
    [0, 1, 2, 4, 10, 17, 29, 35, 44, 46, 47, 49, 60, 61]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_061_66_15 :
    ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 15 := by
  exact certified_six 66
    [0, 1, 2, 4, 5, 16, 28, 32, 39, 45, 47, 49, 52, 57, 61]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_062_66_16 :
    ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 16 := by
  exact certified_six 66
    [0, 1, 2, 3, 8, 11, 15, 27, 31, 36, 42, 44, 45, 49, 50, 57]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_063_67_14 :
    ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 14 := by
  exact certified_six 67
    [0, 1, 2, 4, 5, 21, 23, 35, 37, 43, 50, 58, 61, 62]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_064_67_15 :
    ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 15 := by
  exact certified_six 67
    [0, 1, 2, 4, 7, 11, 16, 19, 33, 42, 43, 49, 53, 54, 61]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_065_67_16 :
    ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 16 := by
  exact certified_six 67
    [0, 1, 2, 3, 6, 15, 21, 25, 32, 43, 48, 53, 55, 56, 59, 60]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_066_68_15 :
    ruzsaNumber 68 = 6 ∧ ∃ A ∈ extremalSets 68, A.card = 15 := by
  exact certified_six 68
    [0, 1, 2, 4, 12, 16, 17, 21, 23, 26, 33, 36, 39, 44, 63]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_067_68_16 :
    ruzsaNumber 68 = 6 ∧ ∃ A ∈ extremalSets 68, A.card = 16 := by
  exact certified_six 68
    [0, 1, 2, 3, 4, 7, 16, 20, 22, 27, 29, 35, 51, 58, 59, 63]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_068_69_15 :
    ruzsaNumber 69 = 6 ∧ ∃ A ∈ extremalSets 69, A.card = 15 := by
  exact certified_six 69
    [0, 1, 2, 3, 5, 13, 17, 23, 31, 35, 44, 48, 55, 63, 64]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_069_69_16 :
    ruzsaNumber 69 = 6 ∧ ∃ A ∈ extremalSets 69, A.card = 16 := by
  exact certified_six 69
    [0, 1, 2, 3, 8, 13, 17, 19, 24, 27, 34, 39, 42, 50, 59, 63]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_070_70_15 :
    ruzsaNumber 70 = 6 ∧ ∃ A ∈ extremalSets 70, A.card = 15 := by
  exact certified_six 70
    [0, 1, 2, 5, 7, 11, 16, 17, 24, 36, 49, 51, 54, 57, 58]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_071_70_16 :
    ruzsaNumber 70 = 6 ∧ ∃ A ∈ extremalSets 70, A.card = 16 := by
  exact certified_six 70
    [0, 1, 2, 4, 12, 17, 27, 31, 37, 42, 46, 48, 49, 51, 63, 64]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_072_71_15 :
    ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 15 := by
  exact certified_six 71
    [0, 1, 2, 4, 19, 23, 25, 35, 41, 52, 53, 58, 61, 66, 68]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_073_71_16 :
    ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 16 := by
  exact certified_six 71
    [0, 1, 2, 3, 7, 8, 11, 22, 25, 26, 28, 34, 38, 56, 58, 63]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_074_71_17 :
    ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 17 := by
  exact certified_six 71
    [0, 1, 2, 4, 5, 10, 14, 18, 29, 32, 37, 48, 49, 51, 55, 58, 60]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_075_72_15 :
    ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 15 := by
  exact certified_six 72
    [0, 1, 2, 5, 6, 9, 23, 33, 36, 44, 47, 49, 56, 58, 66]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_076_72_16 :
    ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 16 := by
  exact certified_six 72
    [0, 1, 2, 3, 5, 10, 11, 25, 28, 32, 40, 45, 56, 58, 61, 63]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_077_72_17 :
    ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 17 := by
  exact certified_six 72
    [0, 1, 2, 4, 9, 24, 27, 33, 41, 43, 44, 48, 51, 54, 55, 60, 68]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_078_73_15 :
    ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 15 := by
  exact certified_six 73
    [0, 1, 2, 3, 5, 16, 18, 19, 24, 25, 44, 52, 56, 62, 66]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_079_73_16 :
    ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 16 := by
  exact certified_six 73
    [0, 1, 2, 3, 5, 12, 13, 20, 22, 28, 33, 34, 51, 58, 61, 69]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_080_73_17 :
    ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 17 := by
  exact certified_six 73
    [0, 1, 2, 4, 5, 12, 13, 34, 37, 42, 48, 51, 52, 54, 58, 59, 65]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_081_74_15 :
    ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 15 := by
  exact certified_six 74
    [0, 1, 2, 5, 7, 14, 17, 33, 36, 44, 50, 53, 54, 63, 68]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_082_74_16 :
    ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 16 := by
  exact certified_six 74
    [0, 1, 2, 3, 7, 9, 10, 12, 16, 26, 28, 29, 33, 39, 44, 62]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_083_74_17 :
    ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 17 := by
  exact certified_six 74
    [0, 1, 2, 4, 11, 13, 15, 16, 19, 24, 30, 42, 50, 52, 55, 68, 69]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_084_75_15 :
    ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 15 := by
  exact certified_six 75
    [0, 1, 2, 5, 11, 14, 23, 33, 34, 40, 48, 51, 53, 59, 72]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_085_75_16 :
    ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 16 := by
  exact certified_six 75
    [0, 1, 2, 4, 17, 21, 22, 28, 35, 41, 45, 59, 64, 65, 67, 70]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_086_75_17 :
    ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 17 := by
  exact certified_six 75
    [0, 1, 2, 3, 5, 6, 12, 13, 15, 31, 42, 49, 55, 57, 58, 63, 71]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_087_76_16 :
    ruzsaNumber 76 = 6 ∧ ∃ A ∈ extremalSets 76, A.card = 16 := by
  exact certified_six 76
    [0, 1, 2, 4, 10, 16, 17, 21, 22, 35, 36, 39, 46, 65, 70, 73]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_088_76_17 :
    ruzsaNumber 76 = 6 ∧ ∃ A ∈ extremalSets 76, A.card = 17 := by
  exact certified_six 76
    [0, 1, 2, 4, 5, 12, 15, 17, 31, 34, 43, 47, 52, 56, 58, 70, 71]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_089_77_15 :
    ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 15 := by
  exact certified_six 77
    [0, 1, 2, 5, 7, 21, 22, 29, 31, 45, 47, 66, 67, 70, 71]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_090_77_16 :
    ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 16 := by
  exact certified_six 77
    [0, 1, 2, 3, 7, 9, 14, 17, 24, 27, 29, 33, 38, 42, 61, 72]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_091_77_17 :
    ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 17 := by
  exact certified_six 77
    [0, 1, 2, 3, 5, 13, 14, 16, 20, 41, 44, 48, 53, 54, 58, 70, 71]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_092_78_16 :
    ruzsaNumber 78 = 6 ∧ ∃ A ∈ extremalSets 78, A.card = 16 := by
  exact certified_six 78
    [0, 1, 2, 5, 7, 18, 25, 41, 47, 50, 52, 56, 66, 68, 70, 71]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_093_78_17 :
    ruzsaNumber 78 = 6 ∧ ∃ A ∈ extremalSets 78, A.card = 17 := by
  exact certified_six 78
    [0, 1, 2, 3, 6, 9, 26, 34, 38, 41, 47, 50, 51, 61, 65, 68, 73]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_094_79_16 :
    ruzsaNumber 79 = 6 ∧ ∃ A ∈ extremalSets 79, A.card = 16 := by
  exact certified_six 79
    [0, 1, 2, 5, 7, 17, 20, 26, 29, 30, 37, 39, 62, 65, 68, 70]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_095_79_17 :
    ruzsaNumber 79 = 6 ∧ ∃ A ∈ extremalSets 79, A.card = 17 := by
  exact certified_six 79
    [0, 1, 2, 3, 9, 10, 12, 21, 36, 44, 48, 52, 54, 59, 61, 65, 66]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_096_80_16 :
    ruzsaNumber 80 = 6 ∧ ∃ A ∈ extremalSets 80, A.card = 16 := by
  exact certified_six 80
    [0, 1, 2, 5, 13, 15, 18, 23, 27, 34, 37, 38, 58, 62, 64, 65]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_097_80_17 :
    ruzsaNumber 80 = 6 ∧ ∃ A ∈ extremalSets 80, A.card = 17 := by
  exact certified_six 80
    [0, 1, 2, 3, 5, 14, 22, 23, 29, 33, 36, 40, 56, 64, 65, 70, 77]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_098_81_16 :
    ruzsaNumber 81 = 6 ∧ ∃ A ∈ extremalSets 81, A.card = 16 := by
  exact certified_six 81
    [0, 1, 2, 3, 7, 10, 20, 23, 27, 32, 36, 38, 42, 50, 65, 76]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_099_81_17 :
    ruzsaNumber 81 = 6 ∧ ∃ A ∈ extremalSets 81, A.card = 17 := by
  exact certified_six 81
    [0, 1, 2, 4, 5, 11, 12, 34, 39, 41, 46, 54, 56, 60, 65, 68, 72]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_100_82_16 :
    ruzsaNumber 82 = 6 ∧ ∃ A ∈ extremalSets 82, A.card = 16 := by
  exact certified_six 82
    [0, 1, 2, 4, 17, 20, 23, 24, 27, 35, 36, 41, 57, 72, 74, 77]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_101_82_17 :
    ruzsaNumber 82 = 6 ∧ ∃ A ∈ extremalSets 82, A.card = 17 := by
  exact certified_six 82
    [0, 1, 2, 3, 7, 11, 16, 17, 24, 29, 34, 36, 43, 54, 62, 74, 77]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_102_83_16 :
    ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 16 := by
  exact certified_six 83
    [0, 1, 2, 3, 8, 11, 34, 38, 41, 45, 50, 53, 59, 63, 69, 70]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_103_83_17 :
    ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 17 := by
  exact certified_six 83
    [0, 1, 2, 3, 7, 8, 18, 22, 27, 30, 40, 48, 50, 55, 61, 68, 74]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_104_83_18 :
    ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 18 := by
  exact certified_six 83
    [0, 1, 2, 3, 6, 14, 15, 20, 36, 47, 54, 55, 57, 60, 62, 64, 67, 71]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_105_84_16 :
    ruzsaNumber 84 = 6 ∧ ∃ A ∈ extremalSets 84, A.card = 16 := by
  exact certified_six 84
    [0, 1, 2, 5, 14, 17, 20, 22, 24, 33, 45, 51, 58, 59, 69, 75]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_106_84_18 :
    ruzsaNumber 84 = 6 ∧ ∃ A ∈ extremalSets 84, A.card = 18 := by
  exact certified_six 84
    [0, 1, 2, 4, 10, 18, 19, 21, 26, 33, 39, 43, 44, 54, 58, 67, 72, 81]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_107_85_17 :
    ruzsaNumber 85 = 6 ∧ ∃ A ∈ extremalSets 85, A.card = 17 := by
  exact certified_six 85
    [0, 1, 2, 4, 7, 22, 36, 38, 46, 52, 59, 60, 64, 67, 75, 76, 79]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_108_85_18 :
    ruzsaNumber 85 = 6 ∧ ∃ A ∈ extremalSets 85, A.card = 18 := by
  exact certified_six 85
    [0, 1, 2, 3, 9, 15, 19, 24, 26, 30, 31, 34, 42, 48, 51, 66, 74, 78]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_109_86_18 :
    ruzsaNumber 86 = 6 ∧ ∃ A ∈ extremalSets 86, A.card = 18 := by
  exact certified_six 86
    [0, 1, 2, 5, 7, 12, 21, 25, 27, 28, 31, 36, 44, 46, 53, 76, 77, 80]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_110_87_17 :
    ruzsaNumber 87 = 6 ∧ ∃ A ∈ extremalSets 87, A.card = 17 := by
  exact certified_six 87
    [0, 1, 2, 6, 9, 13, 28, 29, 31, 38, 43, 52, 54, 64, 69, 72, 83]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_111_87_18 :
    ruzsaNumber 87 = 6 ∧ ∃ A ∈ extremalSets 87, A.card = 18 := by
  exact certified_six 87
    [0, 1, 2, 4, 9, 12, 14, 18, 28, 30, 36, 37, 41, 43, 47, 61, 67, 84]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_112_88_18 :
    ruzsaNumber 88 = 6 ∧ ∃ A ∈ extremalSets 88, A.card = 18 := by
  exact certified_six 88
    [0, 1, 2, 3, 5, 19, 26, 29, 32, 42, 44, 54, 65, 69, 74, 76, 80, 85]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_113_89_17 :
    ruzsaNumber 89 = 6 ∧ ∃ A ∈ extremalSets 89, A.card = 17 := by
  exact certified_six 89
    [0, 1, 2, 3, 8, 12, 14, 31, 34, 38, 43, 53, 56, 65, 73, 76, 80]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_114_89_18 :
    ruzsaNumber 89 = 6 ∧ ∃ A ∈ extremalSets 89, A.card = 18 := by
  exact certified_six 89
    [0, 1, 2, 3, 8, 10, 14, 15, 24, 29, 35, 39, 42, 51, 59, 61, 72, 84]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_115_90_18 :
    ruzsaNumber 90 = 6 ∧ ∃ A ∈ extremalSets 90, A.card = 18 := by
  exact certified_six 90
    [0, 1, 2, 4, 9, 13, 15, 20, 21, 39, 46, 51, 54, 64, 67, 68, 71, 76]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_116_91_17 :
    ruzsaNumber 91 = 6 ∧ ∃ A ∈ extremalSets 91, A.card = 17 := by
  exact certified_six 91
    [0, 1, 2, 6, 7, 17, 19, 27, 30, 35, 39, 41, 42, 44, 48, 62, 72]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_117_91_18 :
    ruzsaNumber 91 = 6 ∧ ∃ A ∈ extremalSets 91, A.card = 18 := by
  exact certified_six 91
    [0, 1, 2, 4, 9, 26, 30, 39, 41, 42, 44, 64, 66, 72, 73, 76, 77, 85]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_118_92_18 :
    ruzsaNumber 92 = 6 ∧ ∃ A ∈ extremalSets 92, A.card = 18 := by
  exact certified_six 92
    [0, 1, 2, 4, 5, 11, 21, 25, 30, 53, 55, 56, 61, 65, 68, 70, 76, 83]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_119_93_18 :
    ruzsaNumber 93 = 6 ∧ ∃ A ∈ extremalSets 93, A.card = 18 := by
  exact certified_six 93
    [0, 1, 2, 4, 10, 12, 16, 19, 32, 39, 44, 50, 58, 70, 71, 75, 79, 80]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_120_93_19 :
    ruzsaNumber 93 = 6 ∧ ∃ A ∈ extremalSets 93, A.card = 19 := by
  exact certified_six 93
    [0, 1, 2, 3, 4, 10, 11, 15, 32, 37, 41, 51, 57, 62, 69, 75, 77, 80, 81]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_121_94_18 :
    ruzsaNumber 94 = 6 ∧ ∃ A ∈ extremalSets 94, A.card = 18 := by
  exact certified_six 94
    [0, 1, 2, 5, 7, 8, 19, 23, 24, 31, 35, 36, 45, 49, 55, 56, 58, 64]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_122_95_19 :
    ruzsaNumber 95 = 6 ∧ ∃ A ∈ extremalSets 95, A.card = 19 := by
  exact certified_six 95
    [0, 1, 2, 3, 6, 9, 11, 30, 43, 46, 47, 53, 57, 65, 73, 78, 80, 82, 85]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_123_96_18 :
    ruzsaNumber 96 = 6 ∧ ∃ A ∈ extremalSets 96, A.card = 18 := by
  exact certified_six 96
    [0, 1, 2, 4, 7, 15, 21, 24, 25, 39, 50, 52, 64, 65, 70, 81, 90, 93]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_124_97_19 :
    ruzsaNumber 97 = 6 ∧ ∃ A ∈ extremalSets 97, A.card = 19 := by
  exact certified_six 97
    [0, 1, 2, 3, 8, 11, 17, 21, 25, 28, 30, 37, 61, 62, 65, 67, 77, 79, 84]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_125_98_19 :
    ruzsaNumber 98 = 6 ∧ ∃ A ∈ extremalSets 98, A.card = 19 := by
  exact certified_six 98
    [0, 1, 2, 3, 5, 8, 33, 38, 43, 47, 50, 54, 64, 70, 72, 73, 79, 87, 88]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_126_99_19 :
    ruzsaNumber 99 = 6 ∧ ∃ A ∈ extremalSets 99, A.card = 19 := by
  exact certified_six 99
    [0, 1, 2, 4, 9, 12, 22, 28, 53, 57, 58, 61, 63, 70, 72, 74, 77, 88, 93]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_127_100_19 :
    ruzsaNumber 100 = 6 ∧ ∃ A ∈ extremalSets 100, A.card = 19 := by
  exact certified_six 100
    [0, 1, 2, 4, 5, 12, 15, 18, 27, 28, 46, 48, 63, 65, 69, 72, 77, 85, 94]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_128_101_18 :
    ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 18 := by
  exact certified_six 101
    [0, 1, 2, 3, 7, 9, 23, 29, 33, 36, 41, 42, 53, 61, 79, 87, 89, 97]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_129_101_19 :
    ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 19 := by
  exact certified_six 101
    [0, 1, 2, 5, 6, 9, 28, 30, 37, 39, 43, 53, 61, 63, 64, 88, 90, 93, 95]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_130_102_19 :
    ruzsaNumber 102 = 6 ∧ ∃ A ∈ extremalSets 102, A.card = 19 := by
  exact certified_six 102
    [0, 1, 2, 5, 6, 15, 18, 21, 24, 31, 32, 38, 59, 67, 69, 78, 80, 84, 92]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_131_103_18 :
    ruzsaNumber 103 = 6 ∧ ∃ A ∈ extremalSets 103, A.card = 18 := by
  exact certified_six 103
    [0, 1, 2, 4, 8, 18, 21, 22, 30, 31, 37, 46, 48, 68, 69, 80, 98, 100]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_132_103_19 :
    ruzsaNumber 103 = 6 ∧ ∃ A ∈ extremalSets 103, A.card = 19 := by
  exact certified_six 103
    [0, 1, 2, 3, 7, 9, 18, 23, 47, 50, 51, 59, 61, 69, 73, 74, 84, 86, 90]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_133_104_19 :
    ruzsaNumber 104 = 6 ∧ ∃ A ∈ extremalSets 104, A.card = 19 := by
  exact certified_six 104
    [0, 1, 2, 4, 12, 14, 18, 19, 23, 31, 51, 57, 64, 73, 79, 82, 84, 87, 97]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_134_105_19 :
    ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 19 := by
  exact certified_six 105
    [0, 1, 2, 3, 6, 7, 18, 20, 24, 26, 31, 34, 49, 58, 64, 72, 75, 84, 94]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_135_105_20 :
    ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 20 := by
  exact certified_six 105
    [0, 1, 2, 4, 9, 12, 14, 21, 35, 37, 42, 48, 56, 66, 67, 79, 80, 83, 85, 89]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_136_106_19 :
    ruzsaNumber 106 = 6 ∧ ∃ A ∈ extremalSets 106, A.card = 19 := by
  exact certified_six 106
    [0, 1, 2, 4, 5, 13, 14, 20, 25, 42, 52, 59, 61, 67, 75, 77, 82, 85, 88]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_137_107_19 :
    ruzsaNumber 107 = 6 ∧ ∃ A ∈ extremalSets 107, A.card = 19 := by
  exact certified_six 107
    [0, 1, 2, 3, 8, 10, 16, 28, 34, 37, 38, 41, 52, 57, 62, 78, 84, 95, 100]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_138_108_19 :
    ruzsaNumber 108 = 6 ∧ ∃ A ∈ extremalSets 108, A.card = 19 := by
  exact certified_six 108
    [0, 1, 2, 5, 11, 25, 36, 55, 61, 63, 68, 70, 76, 80, 87, 91, 92, 96, 99]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_139_109_20 :
    ruzsaNumber 109 = 6 ∧ ∃ A ∈ extremalSets 109, A.card = 20 := by
  exact certified_six 109
    [0, 1, 2, 4, 9, 11, 15, 24, 35, 36, 37, 40, 54, 62, 64, 67, 76, 83, 95, 101]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_140_110_20 :
    ruzsaNumber 110 = 6 ∧ ∃ A ∈ extremalSets 110, A.card = 20 := by
  exact certified_six 110
    [0, 1, 2, 3, 7, 10, 19, 21, 25, 29, 42, 46, 51, 53, 56, 67, 72, 80, 87, 100]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_141_111_19 :
    ruzsaNumber 111 = 6 ∧ ∃ A ∈ extremalSets 111, A.card = 19 := by
  exact certified_six 111
    [0, 1, 2, 5, 7, 11, 24, 27, 31, 45, 63, 65, 74, 77, 78, 86, 93, 105, 107]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_142_112_20 :
    ruzsaNumber 112 = 6 ∧ ∃ A ∈ extremalSets 112, A.card = 20 := by
  exact certified_six 112
    [0, 1, 2, 3, 8, 12, 16, 37, 40, 45, 48, 52, 54, 63, 71, 85, 86, 93, 95, 98]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_143_114_20 :
    ruzsaNumber 114 = 6 ∧ ∃ A ∈ extremalSets 114, A.card = 20 := by
  exact certified_six 114
    [0, 1, 2, 3, 7, 21, 25, 28, 33, 38, 44, 46, 57, 61, 66, 68, 89, 105, 106, 108]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_144_115_20 :
    ruzsaNumber 115 = 6 ∧ ∃ A ∈ extremalSets 115, A.card = 20 := by
  exact certified_six 115
    [0, 1, 2, 3, 7, 10, 13, 28, 29, 35, 38, 40, 44, 51, 52, 82, 93, 96, 98, 111]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_145_117_21 :
    ruzsaNumber 117 = 6 ∧ ∃ A ∈ extremalSets 117, A.card = 21 := by
  exact certified_six 117
    [5, 9, 10, 30, 38, 44, 49, 53, 56, 58, 60, 70, 72, 73, 85, 94, 95, 100, 101, 103, 109]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_146_127_22 :
    ruzsaNumber 127 = 6 ∧ ∃ A ∈ extremalSets 127, A.card = 22 := by
  exact certified_six 127
    [0, 1, 2, 5, 6, 10, 13, 23, 29, 30, 39, 62, 73, 81, 82, 84, 87, 94, 96, 102, 109, 113]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_147_133_21 :
    ruzsaNumber 133 = 6 ∧ ∃ A ∈ extremalSets 133, A.card = 21 := by
  exact certified_six 133
    [0, 1, 2, 4, 9, 18, 20, 21, 25, 31, 53, 60, 66, 70, 74, 84, 96, 107, 108, 114, 122]
    (by decide) (by decide) (by decide) rfl rfl

theorem cert_r5_148_133_22 :
    ruzsaNumber 133 = 6 ∧ ∃ A ∈ extremalSets 133, A.card = 22 := by
  exact certified_six 133
    [0, 1, 2, 4, 12, 14, 18, 19, 39, 44, 49, 52, 59, 68, 71, 72, 90, 99, 101, 113, 126, 129]
    (by decide) (by decide) (by decide) rfl rfl
theorem ruzsa_exact_six_round5 :
    (ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 12)
    ∧
    (ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 13)
    ∧
    (ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 14)
    ∧
    (ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 12)
    ∧
    (ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 13)
    ∧
    (ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 14)
    ∧
    (ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 12)
    ∧
    (ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 13)
    ∧
    (ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 14)
    ∧
    (ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 12)
    ∧
    (ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 13)
    ∧
    (ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 14)
    ∧
    (ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 12)
    ∧
    (ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 13)
    ∧
    (ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 14)
    ∧
    (ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 12)
    ∧
    (ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 13)
    ∧
    (ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 14)
    ∧
    (ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 12)
    ∧
    (ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 13)
    ∧
    (ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 14)
    ∧
    (ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 13)
    ∧
    (ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 14)
    ∧
    (ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 15)
    ∧
    (ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 13)
    ∧
    (ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 14)
    ∧
    (ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 15)
    ∧
    (ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 13)
    ∧
    (ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 14)
    ∧
    (ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 15)
    ∧
    (ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 13)
    ∧
    (ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 14)
    ∧
    (ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 15)
    ∧
    (ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 13)
    ∧
    (ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 14)
    ∧
    (ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 15)
    ∧
    (ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 13)
    ∧
    (ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 14)
    ∧
    (ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 15)
    ∧
    (ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 13)
    ∧
    (ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 14)
    ∧
    (ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 15)
    ∧
    (ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 13)
    ∧
    (ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 14)
    ∧
    (ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 15)
    ∧
    (ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 14)
    ∧
    (ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 15)
    ∧
    (ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 16)
    ∧
    (ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 14)
    ∧
    (ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 15)
    ∧
    (ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 16)
    ∧
    (ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 14)
    ∧
    (ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 15)
    ∧
    (ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 16)
    ∧
    (ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 14)
    ∧
    (ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 15)
    ∧
    (ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 16)
    ∧
    (ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 14)
    ∧
    (ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 15)
    ∧
    (ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 16)
    ∧
    (ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 14)
    ∧
    (ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 15)
    ∧
    (ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 16)
    ∧
    (ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 14)
    ∧
    (ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 15)
    ∧
    (ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 16)
    ∧
    (ruzsaNumber 68 = 6 ∧ ∃ A ∈ extremalSets 68, A.card = 15)
    ∧
    (ruzsaNumber 68 = 6 ∧ ∃ A ∈ extremalSets 68, A.card = 16)
    ∧
    (ruzsaNumber 69 = 6 ∧ ∃ A ∈ extremalSets 69, A.card = 15)
    ∧
    (ruzsaNumber 69 = 6 ∧ ∃ A ∈ extremalSets 69, A.card = 16)
    ∧
    (ruzsaNumber 70 = 6 ∧ ∃ A ∈ extremalSets 70, A.card = 15)
    ∧
    (ruzsaNumber 70 = 6 ∧ ∃ A ∈ extremalSets 70, A.card = 16)
    ∧
    (ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 15)
    ∧
    (ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 16)
    ∧
    (ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 17)
    ∧
    (ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 15)
    ∧
    (ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 16)
    ∧
    (ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 17)
    ∧
    (ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 15)
    ∧
    (ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 16)
    ∧
    (ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 17)
    ∧
    (ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 15)
    ∧
    (ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 16)
    ∧
    (ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 17)
    ∧
    (ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 15)
    ∧
    (ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 16)
    ∧
    (ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 17)
    ∧
    (ruzsaNumber 76 = 6 ∧ ∃ A ∈ extremalSets 76, A.card = 16)
    ∧
    (ruzsaNumber 76 = 6 ∧ ∃ A ∈ extremalSets 76, A.card = 17)
    ∧
    (ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 15)
    ∧
    (ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 16)
    ∧
    (ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 17)
    ∧
    (ruzsaNumber 78 = 6 ∧ ∃ A ∈ extremalSets 78, A.card = 16)
    ∧
    (ruzsaNumber 78 = 6 ∧ ∃ A ∈ extremalSets 78, A.card = 17)
    ∧
    (ruzsaNumber 79 = 6 ∧ ∃ A ∈ extremalSets 79, A.card = 16)
    ∧
    (ruzsaNumber 79 = 6 ∧ ∃ A ∈ extremalSets 79, A.card = 17)
    ∧
    (ruzsaNumber 80 = 6 ∧ ∃ A ∈ extremalSets 80, A.card = 16)
    ∧
    (ruzsaNumber 80 = 6 ∧ ∃ A ∈ extremalSets 80, A.card = 17)
    ∧
    (ruzsaNumber 81 = 6 ∧ ∃ A ∈ extremalSets 81, A.card = 16)
    ∧
    (ruzsaNumber 81 = 6 ∧ ∃ A ∈ extremalSets 81, A.card = 17)
    ∧
    (ruzsaNumber 82 = 6 ∧ ∃ A ∈ extremalSets 82, A.card = 16)
    ∧
    (ruzsaNumber 82 = 6 ∧ ∃ A ∈ extremalSets 82, A.card = 17)
    ∧
    (ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 16)
    ∧
    (ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 17)
    ∧
    (ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 18)
    ∧
    (ruzsaNumber 84 = 6 ∧ ∃ A ∈ extremalSets 84, A.card = 16)
    ∧
    (ruzsaNumber 84 = 6 ∧ ∃ A ∈ extremalSets 84, A.card = 18)
    ∧
    (ruzsaNumber 85 = 6 ∧ ∃ A ∈ extremalSets 85, A.card = 17)
    ∧
    (ruzsaNumber 85 = 6 ∧ ∃ A ∈ extremalSets 85, A.card = 18)
    ∧
    (ruzsaNumber 86 = 6 ∧ ∃ A ∈ extremalSets 86, A.card = 18)
    ∧
    (ruzsaNumber 87 = 6 ∧ ∃ A ∈ extremalSets 87, A.card = 17)
    ∧
    (ruzsaNumber 87 = 6 ∧ ∃ A ∈ extremalSets 87, A.card = 18)
    ∧
    (ruzsaNumber 88 = 6 ∧ ∃ A ∈ extremalSets 88, A.card = 18)
    ∧
    (ruzsaNumber 89 = 6 ∧ ∃ A ∈ extremalSets 89, A.card = 17)
    ∧
    (ruzsaNumber 89 = 6 ∧ ∃ A ∈ extremalSets 89, A.card = 18)
    ∧
    (ruzsaNumber 90 = 6 ∧ ∃ A ∈ extremalSets 90, A.card = 18)
    ∧
    (ruzsaNumber 91 = 6 ∧ ∃ A ∈ extremalSets 91, A.card = 17)
    ∧
    (ruzsaNumber 91 = 6 ∧ ∃ A ∈ extremalSets 91, A.card = 18)
    ∧
    (ruzsaNumber 92 = 6 ∧ ∃ A ∈ extremalSets 92, A.card = 18)
    ∧
    (ruzsaNumber 93 = 6 ∧ ∃ A ∈ extremalSets 93, A.card = 18)
    ∧
    (ruzsaNumber 93 = 6 ∧ ∃ A ∈ extremalSets 93, A.card = 19)
    ∧
    (ruzsaNumber 94 = 6 ∧ ∃ A ∈ extremalSets 94, A.card = 18)
    ∧
    (ruzsaNumber 95 = 6 ∧ ∃ A ∈ extremalSets 95, A.card = 19)
    ∧
    (ruzsaNumber 96 = 6 ∧ ∃ A ∈ extremalSets 96, A.card = 18)
    ∧
    (ruzsaNumber 97 = 6 ∧ ∃ A ∈ extremalSets 97, A.card = 19)
    ∧
    (ruzsaNumber 98 = 6 ∧ ∃ A ∈ extremalSets 98, A.card = 19)
    ∧
    (ruzsaNumber 99 = 6 ∧ ∃ A ∈ extremalSets 99, A.card = 19)
    ∧
    (ruzsaNumber 100 = 6 ∧ ∃ A ∈ extremalSets 100, A.card = 19)
    ∧
    (ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 18)
    ∧
    (ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 19)
    ∧
    (ruzsaNumber 102 = 6 ∧ ∃ A ∈ extremalSets 102, A.card = 19)
    ∧
    (ruzsaNumber 103 = 6 ∧ ∃ A ∈ extremalSets 103, A.card = 18)
    ∧
    (ruzsaNumber 103 = 6 ∧ ∃ A ∈ extremalSets 103, A.card = 19)
    ∧
    (ruzsaNumber 104 = 6 ∧ ∃ A ∈ extremalSets 104, A.card = 19)
    ∧
    (ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 19)
    ∧
    (ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 20)
    ∧
    (ruzsaNumber 106 = 6 ∧ ∃ A ∈ extremalSets 106, A.card = 19)
    ∧
    (ruzsaNumber 107 = 6 ∧ ∃ A ∈ extremalSets 107, A.card = 19)
    ∧
    (ruzsaNumber 108 = 6 ∧ ∃ A ∈ extremalSets 108, A.card = 19)
    ∧
    (ruzsaNumber 109 = 6 ∧ ∃ A ∈ extremalSets 109, A.card = 20)
    ∧
    (ruzsaNumber 110 = 6 ∧ ∃ A ∈ extremalSets 110, A.card = 20)
    ∧
    (ruzsaNumber 111 = 6 ∧ ∃ A ∈ extremalSets 111, A.card = 19)
    ∧
    (ruzsaNumber 112 = 6 ∧ ∃ A ∈ extremalSets 112, A.card = 20)
    ∧
    (ruzsaNumber 114 = 6 ∧ ∃ A ∈ extremalSets 114, A.card = 20)
    ∧
    (ruzsaNumber 115 = 6 ∧ ∃ A ∈ extremalSets 115, A.card = 20)
    ∧
    (ruzsaNumber 117 = 6 ∧ ∃ A ∈ extremalSets 117, A.card = 21)
    ∧
    (ruzsaNumber 127 = 6 ∧ ∃ A ∈ extremalSets 127, A.card = 22)
    ∧
    (ruzsaNumber 133 = 6 ∧ ∃ A ∈ extremalSets 133, A.card = 21)
    ∧
    (ruzsaNumber 133 = 6 ∧ ∃ A ∈ extremalSets 133, A.card = 22) := by
  exact ⟨cert_r5_000_46_12, cert_r5_001_46_13, cert_r5_002_46_14, cert_r5_003_47_12, cert_r5_004_47_13, cert_r5_005_47_14, cert_r5_006_48_12, cert_r5_007_48_13, cert_r5_008_48_14, cert_r5_009_49_12, cert_r5_010_49_13, cert_r5_011_49_14, cert_r5_012_50_12, cert_r5_013_50_13, cert_r5_014_50_14, cert_r5_015_51_12, cert_r5_016_51_13, cert_r5_017_51_14, cert_r5_018_52_12, cert_r5_019_52_13, cert_r5_020_52_14, cert_r5_021_53_13, cert_r5_022_53_14, cert_r5_023_53_15, cert_r5_024_54_13, cert_r5_025_54_14, cert_r5_026_54_15, cert_r5_027_55_13, cert_r5_028_55_14, cert_r5_029_55_15, cert_r5_030_56_13, cert_r5_031_56_14, cert_r5_032_56_15, cert_r5_033_57_13, cert_r5_034_57_14, cert_r5_035_57_15, cert_r5_036_58_13, cert_r5_037_58_14, cert_r5_038_58_15, cert_r5_039_59_13, cert_r5_040_59_14, cert_r5_041_59_15, cert_r5_042_60_13, cert_r5_043_60_14, cert_r5_044_60_15, cert_r5_045_61_14, cert_r5_046_61_15, cert_r5_047_61_16, cert_r5_048_62_14, cert_r5_049_62_15, cert_r5_050_62_16, cert_r5_051_63_14, cert_r5_052_63_15, cert_r5_053_63_16, cert_r5_054_64_14, cert_r5_055_64_15, cert_r5_056_64_16, cert_r5_057_65_14, cert_r5_058_65_15, cert_r5_059_65_16, cert_r5_060_66_14, cert_r5_061_66_15, cert_r5_062_66_16, cert_r5_063_67_14, cert_r5_064_67_15, cert_r5_065_67_16, cert_r5_066_68_15, cert_r5_067_68_16, cert_r5_068_69_15, cert_r5_069_69_16, cert_r5_070_70_15, cert_r5_071_70_16, cert_r5_072_71_15, cert_r5_073_71_16, cert_r5_074_71_17, cert_r5_075_72_15, cert_r5_076_72_16, cert_r5_077_72_17, cert_r5_078_73_15, cert_r5_079_73_16, cert_r5_080_73_17, cert_r5_081_74_15, cert_r5_082_74_16, cert_r5_083_74_17, cert_r5_084_75_15, cert_r5_085_75_16, cert_r5_086_75_17, cert_r5_087_76_16, cert_r5_088_76_17, cert_r5_089_77_15, cert_r5_090_77_16, cert_r5_091_77_17, cert_r5_092_78_16, cert_r5_093_78_17, cert_r5_094_79_16, cert_r5_095_79_17, cert_r5_096_80_16, cert_r5_097_80_17, cert_r5_098_81_16, cert_r5_099_81_17, cert_r5_100_82_16, cert_r5_101_82_17, cert_r5_102_83_16, cert_r5_103_83_17, cert_r5_104_83_18, cert_r5_105_84_16, cert_r5_106_84_18, cert_r5_107_85_17, cert_r5_108_85_18, cert_r5_109_86_18, cert_r5_110_87_17, cert_r5_111_87_18, cert_r5_112_88_18, cert_r5_113_89_17, cert_r5_114_89_18, cert_r5_115_90_18, cert_r5_116_91_17, cert_r5_117_91_18, cert_r5_118_92_18, cert_r5_119_93_18, cert_r5_120_93_19, cert_r5_121_94_18, cert_r5_122_95_19, cert_r5_123_96_18, cert_r5_124_97_19, cert_r5_125_98_19, cert_r5_126_99_19, cert_r5_127_100_19, cert_r5_128_101_18, cert_r5_129_101_19, cert_r5_130_102_19, cert_r5_131_103_18, cert_r5_132_103_19, cert_r5_133_104_19, cert_r5_134_105_19, cert_r5_135_105_20, cert_r5_136_106_19, cert_r5_137_107_19, cert_r5_138_108_19, cert_r5_139_109_20, cert_r5_140_110_20, cert_r5_141_111_19, cert_r5_142_112_20, cert_r5_143_114_20, cert_r5_144_115_20, cert_r5_145_117_21, cert_r5_146_127_22, cert_r5_147_133_21, cert_r5_148_133_22⟩


end Arxiv.«2606.11069»
