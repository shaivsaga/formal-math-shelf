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
# The coprime central band for rows 2^r + 2

Partial results toward Chung's conjecture (arXiv:2612.11603). We determine
all valuations other than the possible excess at 3 and reduce exactness
to the existence of a single ternary witness.

The four definitions below are from FormalConjectures, CentralBinomialGcd
at cf95275ab9c5. For each positive multiple r of six, the gcd equals
(2^(r+2) + 8) · 3^t with 0 ≤ t ≤ v₃(r). Theorems with suffixes
`_first_period` and `_exceptions` prove exact equality through 2 · 3^44
and confine any failure to at most 401 classes modulo 2 · 3^44.

The data in the second half are independently checked by the Lean kernel.
For an overview of the arithmetic argument, see `valid.binary`,
`residual_three`, `gcdCoprimeBand_two_pow_add_two_iff`, and
`gcdCoprimeBand_two_pow_add_two_of_minFac`.
-/

namespace Arxiv.«2612.11603»

/-- The largest prime power not exceeding `n`. -/
noncomputable def largestPrimePower (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ IsPrimePow m}

/-- The prime $p$ with $p^e$ the largest prime power not exceeding `n`. -/
noncomputable def distinguishedPrime (n : ℕ) : ℕ :=
  (largestPrimePower n).minFac

/-- Soulé's threshold $b(n) = n - p^e$, where $p^e$ is the largest prime power not exceeding
`n`. -/
noncomputable def soule (n : ℕ) : ℕ :=
  n - largestPrimePower n

/-- The gcd of the binomial coefficients $C(n, k)$ with $b(n) < k < n - b(n)$ and
$\gcd(n, k) = 1$. -/
noncomputable def gcdCoprimeBand (n : ℕ) : ℕ :=
  ((Finset.Ioo (soule n) (n - soule n)).filter (Nat.Coprime n)).gcd (n.choose ·)

namespace Band

open Nat

/-! ## The two integers above the power of two -/

lemma lower_bound {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) : 64 ≤ 2 ^ r :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ r by omega)

lemma power_mod {b m d r : ℕ} (h : b ^ d ≡ 1 [MOD m]) :
    b ^ r ≡ b ^ (r % d) [MOD m] := by
  calc
    b ^ r = b ^ (r % d) * (b ^ d) ^ (r / d) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ b ^ (r % d) * 1 ^ (r / d) [MOD m] := (h.pow _).mul_left _
    _ = b ^ (r % d) := by simp

lemma mod_nine {r : ℕ} (h6 : r % 6 = 0) : 2 ^ r % 9 = 1 := by
  have h := power_mod (r := r) (by decide : 2 ^ 6 ≡ 1 [MOD 9])
  rw [h6] at h
  exact h

lemma two_dvd {r : ℕ} (hr : 0 < r) : 2 ∣ 2 ^ r + 2 :=
  dvd_add (dvd_pow_self 2 hr.ne') (dvd_refl _)

lemma three_dvd {r : ℕ} (h6 : r % 6 = 0) : 3 ∣ 2 ^ r + 2 := by
  have := mod_nine h6
  omega

lemma coprime_five {r : ℕ} (h6 : r % 6 = 0) : (2 ^ r + 2).Coprime 5 := by
  have h := (power_mod (r := r) (by decide : 2 ^ 4 ≡ 1 [MOD 5])).add_right 2
  rw [Nat.coprime_iff_gcd_eq_one, h.gcd_eq]
  rcases show r % 4 = 0 ∨ r % 4 = 2 by omega with e | e <;> rw [e] <;> decide

lemma not_pp_row {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) : ¬ IsPrimePow (2 ^ r + 2) := by
  intro h
  have hu := isPrimePow_iff_unique_prime_dvd.mp h
  have : 2 = 3 := hu.unique ⟨prime_two, two_dvd hr⟩ ⟨prime_three, three_dvd h6⟩
  omega

lemma not_pp_cube {a : ℕ} (ha : 4 ≤ a) (h3 : a % 3 = 1) :
    ¬ IsPrimePow (a ^ 3 + 1) := by
  let b := (a + 1) * (a - 2) + 3
  have hb : 1 < b := by unfold b; omega
  have he : a ^ 3 + 1 = (a + 1) * b := by
    unfold b
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
    rw [hu, Nat.add_sub_cancel_left]
    ring
  have hc : (a + 1).Coprime b := by
    unfold b
    rw [Nat.coprime_mul_left_add_right, Nat.coprime_comm, prime_three.coprime_iff_not_dvd]
    omega
  rw [he]
  intro h
  rcases (hc.isPrimePow_dvd_mul h).mp (dvd_refl _) with h₁ | h₂
  · have := Nat.le_of_dvd (by omega : 0 < a + 1) h₁
    nlinarith
  · have := Nat.le_of_dvd (by omega : 0 < b) h₂
    nlinarith

lemma not_pp_predecessor {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) :
    ¬ IsPrimePow (2 ^ r + 1) := by
  let s := r / 6
  have hs : 0 < s := by unfold s; omega
  have h : 2 ^ r = (4 ^ s) ^ 3 := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]
    congr 1
    unfold s
    omega
  rw [h]
  apply not_pp_cube (Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ s from hs))
  change 4 ^ s ≡ 1 [MOD 3]
  simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow s

lemma largest {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) :
    largestPrimePower (2 ^ r + 2) = 2 ^ r := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨by omega, prime_two.isPrimePow.pow hr.ne'⟩, ?_⟩
  rintro m ⟨hm, hp⟩
  by_contra! h
  rcases show m = 2 ^ r + 1 ∨ m = 2 ^ r + 2 by omega with rfl | rfl
  · exact not_pp_predecessor hr h6 hp
  · exact not_pp_row hr h6 hp

lemma soule_eq {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) : soule (2 ^ r + 2) = 2 := by
  rw [soule, largest hr h6]
  omega

def valid (r k : ℕ) := 2 < k ∧ k < 2 ^ r ∧ (2 ^ r + 2).Coprime k

lemma band_dvd {r d : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) :
    d ∣ gcdCoprimeBand (2 ^ r + 2) ↔ ∀ k, valid r k → d ∣ (2 ^ r + 2).choose k := by
  simp only [gcdCoprimeBand, soule_eq hr h6, Nat.add_sub_cancel, Finset.dvd_gcd_iff,
    Finset.mem_filter, Finset.mem_Ioo, valid, and_assoc]

lemma valid_five {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) : valid r 5 :=
  ⟨by decide, lt_of_lt_of_le (by decide) (lower_bound hr h6), coprime_five h6⟩

/-! ## A valuation identity for the two extra rows -/

lemma binom_identity {r k : ℕ} (hk : 0 < k) :
    (2 ^ r + 2) * (2 ^ r + 1).choose (k - 1) = (2 ^ r + 2).choose k * k := by
  simpa only [Nat.sub_add_cancel hk] using Nat.add_one_mul_choose_eq (2 ^ r + 1) (k - 1)

lemma valid.row_dvd {r k : ℕ} (h : valid r k) : 2 ^ r + 2 ∣ (2 ^ r + 2).choose k := by
  apply h.2.2.dvd_of_dvd_mul_right
  rw [← binom_identity (show 0 < k from lt_trans (by decide) h.1)]
  exact dvd_mul_right _ _

lemma valid.two_coprime {r k : ℕ} (hr : 0 < r) (h : valid r k) : Coprime 2 k :=
  h.2.2.of_dvd_left (two_dvd hr)

lemma valid.half_ne {r k : ℕ} (h : valid r k) : 2 * k ≠ 2 ^ r + 2 := by
  intro he
  have hc := h.2.2
  rw [← he, Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right (dvd_mul_left _ _)] at hc
  exact (show k ≠ 1 by have := h.1; omega) hc

/-- For an admissible index both k and the complementary index are odd.
The recursion to row 2^r therefore introduces no additional factor of 2. -/
lemma valid.binary {r k : ℕ} (hr : 0 < r) (h : valid r k) :
    ((2 ^ r + 1).choose (k - 1)).factorization 2 + (k - 1).factorization 2 = r := by
  have hlt := h.2.1
  have hkp := h.1
  have hodd := Nat.odd_iff.mp (Nat.coprime_two_left.mp (h.two_coprime hr))
  have heven := two_dvd hr
  have h₁ : ¬2 ∣ 2 ^ r + 1 := by omega
  have h₂ : ¬2 ∣ 2 ^ r + 1 - (k - 1) := by omega
  have he := congrArg (fun t : ℕ => t.factorization 2) (Nat.choose_mul_succ_eq (2 ^ r) (k - 1))
  rw [Nat.factorization_mul (choose_ne_zero (by omega)) (by omega),
    Nat.factorization_mul (choose_ne_zero (by omega)) (by omega),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h₁,
    Nat.factorization_eq_zero_of_not_dvd h₂, add_zero, add_zero] at he
  rw [← he]
  exact Nat.factorization_choose_prime_pow_add_factorization prime_two (by omega) (by omega)

lemma valid.binary_lower {r k : ℕ} (hr : 0 < r) (h : valid r k) :
    4 ∣ (2 ^ r + 1).choose (k - 1) := by
  have hk := h.1
  have hlt := h.2.1
  have hval := h.binary hr
  apply (prime_two.pow_dvd_iff_le_factorization (k := 2) (choose_ne_zero (by omega))).mpr
  by_contra! hs
  have hdiv : 2 ^ (r - 1) ∣ k - 1 :=
    (prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hpow : 2 ^ r = 2 ^ (r - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  obtain ⟨m, hm⟩ := hdiv
  have hm' : m < 2 := by
    apply (Nat.mul_lt_mul_left (show 0 < 2 ^ (r - 1) by positivity)).mp
    omega
  have hm₁ : m = 1 := by
    by_contra! hne
    rw [show m = 0 by omega, mul_zero] at hm
    omega
  rw [hm₁, mul_one] at hm
  exact h.half_ne (by omega)

lemma valid.four_row_dvd {r k : ℕ} (hr : 0 < r) (h : valid r k) :
    (2 ^ r + 2) * 4 ∣ (2 ^ r + 2).choose k := by
  have hc : ((2 ^ r + 2) * 4).Coprime k := h.2.2.mul_left ((h.two_coprime hr).pow_left 2)
  apply hc.dvd_of_dvd_mul_right
  rw [← binom_identity (show 0 < k from lt_trans (by decide) h.1)]
  exact Nat.mul_dvd_mul_left _ (h.binary_lower hr)

lemma binary_witness {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) :
    ∃ k, valid r k ∧ ¬8 ∣ (2 ^ r + 1).choose (k - 1) := by
  let b := 2 ^ (r - 2)
  have he : 2 ^ r = b * 4 := by
    change 2 ^ r = 2 ^ (r - 2) * 2 ^ 2
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  have hb : 2 ∣ b := dvd_pow_self 2 (show r - 2 ≠ 0 by omega)
  have hl := lower_bound hr h6
  have hvalid : valid r (b + 1) := by
    refine ⟨by omega, by omega, ?_⟩
    have h : (b + 1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    rw [Nat.coprime_comm]
    rw [← Nat.coprime_sub_self_right (show b + 1 ≤ 2 ^ r + 2 by omega),
      ← Nat.coprime_sub_self_right (show b + 1 ≤ 2 ^ r + 2 - (b + 1) by omega),
      show 2 ^ r + 2 - (b + 1) - (b + 1) = 2 * b by omega]
    exact h.mul_right (by simp)
  refine ⟨b + 1, hvalid, ?_⟩
  have hval := hvalid.binary hr
  rw [Nat.add_sub_cancel, show b = 2 ^ (r - 2) from rfl, Nat.factorization_pow_self prime_two] at hval
  intro hd
  have hlb := (prime_two.pow_dvd_iff_le_factorization (k := 3)
    (show (2 ^ r + 1).choose (b + 1 - 1) ≠ 0 from choose_ne_zero (by omega))).mp hd
  rw [Nat.add_sub_cancel] at hlb
  unfold b at hlb
  omega

/-! ## Odd primes -/

lemma not_dvd_choose_of_lt {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) (hn : n < p) :
    ¬ p ∣ n.choose k := by
  intro h
  apply hn.not_ge
  apply hp.dvd_factorial.mp
  rw [← Nat.choose_mul_factorial_mul_factorial hkn]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

lemma choose_pow_mod {p : ℕ} (hp : p.Prime) (n s : ℕ) :
    n.choose (p ^ s) ≡ n / p ^ s [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction s generalizing n with
  | zero => simp [Nat.ModEq.refl]
  | succ s ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := n) (k := p ^ (s + 1))
    rw [Nat.pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos,
      Nat.choose_zero_right, one_mul] at h
    have he := h.trans (ih _)
    rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at he

/-- For a prime outside the row's factorization the largest power of
that prime in range selects a nonzero leading digit in Lucas's theorem. -/
lemma no_external_prime {r p : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    (hp : p.Prime) (hpnd : ¬p ∣ 2 ^ r + 2) : ¬p ∣ gcdCoprimeBand (2 ^ r + 2) := by
  intro hd
  have h := (band_dvd hr h6).mp hd
  by_cases hpn : p ≤ 2 ^ r + 2
  · let s := Nat.log p (2 ^ r + 2)
    have hs : 0 < s := Nat.log_pos hp.one_lt hpn
    have hpe : p ≠ 2 := by rintro rfl; exact hpnd (two_dvd hr)
    have hp2 : 2 < p := by have := hp.two_le; omega
    have hl : 2 < p ^ s := hp2.trans_le (Nat.le_self_pow hs.ne' _)
    have hu : p ^ s ≤ 2 ^ r + 2 := Nat.pow_log_le_self _ (by positivity)
    have hpp := hp.isPrimePow.pow hs.ne'
    have hlt : p ^ s < 2 ^ r := by
      by_contra! hge
      rcases show p ^ s = 2 ^ r ∨ p ^ s = 2 ^ r + 1 ∨ p ^ s = 2 ^ r + 2 by omega with e | e | e
      · have hpdiv : p ∣ 2 ^ r := e ▸ dvd_pow_self p hs.ne'
        exact hpe ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow hpdiv))
      · exact not_pp_predecessor hr h6 (e ▸ hpp)
      · exact not_pp_row hr h6 (e ▸ hpp)
    have hc := hp.coprime_pow_of_not_dvd (m := s) hpnd
    have hd' := ((choose_pow_mod hp (2 ^ r + 2) s).dvd_iff (dvd_refl p)).mp
      (h (p ^ s) ⟨hl, hlt, hc⟩)
    have hu' : (2 ^ r + 2) / p ^ s < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← Nat.pow_succ']
      exact Nat.lt_pow_succ_log_self hp.one_lt _
    exact hu'.not_ge (Nat.le_of_dvd (Nat.div_pos hu (pow_pos hp.pos _)) hd')
  · have hl := lower_bound hr h6
    exact not_dvd_choose_of_lt hp (by omega : 5 ≤ 2 ^ r + 2) (by omega) (h 5 (valid_five hr h6))

/-- At a prime divisor p ≥ 5 of the row, index 5 is enough. The units
digit of the preceding row in base p is p−1. -/
lemma no_large_prime {r p : ℕ} (hp : p.Prime) (hlarge : 5 ≤ p) (hd : p ∣ 2 ^ r + 2) :
    ¬ p ∣ (2 ^ r + 1).choose 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hmod : (2 ^ r + 1) % p = p - 1 := by
    have h : ((2 ^ r + 1) % p + 1) % p = 0 := by
      rw [Nat.mod_add_mod]
      exact Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt := Nat.mod_lt (2 ^ r + 1) hp.pos
    have he : (2 ^ r + 1) % p + 1 = p := by
      by_contra! hne
      rw [Nat.mod_eq_of_lt (by omega : (2 ^ r + 1) % p + 1 < p)] at h
      omega
    omega
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2 ^ r + 1) (k := 4)
  rw [hmod, Nat.mod_eq_of_lt (by omega : 4 < p), Nat.div_eq_of_lt (by omega : 4 < p),
    Nat.choose_zero_right, mul_one] at h
  exact mt ((h.dvd_iff (dvd_refl p)).mp) (not_dvd_choose_of_lt hp (by omega) (by omega))

lemma target_eq (r : ℕ) : 2 ^ (r + 2) + 8 = (2 ^ r + 2) * 4 := by
  rw [pow_add]
  ring

lemma residual_dvd {r k m : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    (hm : (2 ^ r + 2) * m ∣ gcdCoprimeBand (2 ^ r + 2)) (hk : valid r k) :
    m ∣ (2 ^ r + 1).choose (k - 1) := by
  have hd := (band_dvd hr h6).mp hm k hk
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ r + 2)
  rw [binom_identity (lt_trans (by decide) hk.1)]
  exact dvd_mul_of_dvd_left hd _

lemma residual_three {r m : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    (hm : gcdCoprimeBand (2 ^ r + 2) = (2 ^ r + 2) * 4 * m) :
    ∀ {p : ℕ}, p.Prime → p ∣ m → p = 3 := by
  intro p hp hd
  have hpg : p ∣ gcdCoprimeBand (2 ^ r + 2) := by rw [hm]; exact dvd_mul_of_dvd_right hd _
  have hpn : p ∣ 2 ^ r + 2 := by_contra fun h => no_external_prime hr h6 hp h hpg
  have hmult : (2 ^ r + 2) * (4 * p) ∣ gcdCoprimeBand (2 ^ r + 2) := by
    rw [hm, ← mul_assoc]
    exact Nat.mul_dvd_mul_left _ hd
  have hp2 : p ≠ 2 := by
    intro he
    obtain ⟨k, hk, hn⟩ := binary_witness hr h6
    rw [he] at hmult
    exact hn (residual_dvd hr h6 hmult hk)
  have hlt : p < 5 := by
    by_contra! h
    have hc := residual_dvd hr h6 hmult (valid_five hr h6)
    exact no_large_prime hp h hpn (dvd_trans (dvd_mul_left _ _) hc)
  have := hp.two_le
  have := hp.eq_two_or_odd
  omega

end Band

open Band

/-- Uniform determination of every prime valuation except the excess at 3. -/
theorem gcdCoprimeBand_two_pow_add_two_up_to_three (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0) :
    ∃ t : ℕ, gcdCoprimeBand (2 ^ r + 2) = (2 ^ (r + 2) + 8) * 3 ^ t := by
  have hd : (2 ^ r + 2) * 4 ∣ gcdCoprimeBand (2 ^ r + 2) :=
    (band_dvd hr h6).mpr fun _ h => h.four_row_dvd hr
  obtain ⟨m, hm⟩ := hd
  have hm0 : m ≠ 0 := by
    intro he
    exact (by decide : 2 ≠ 3) (residual_three hr h6 hm Nat.prime_two (he ▸ dvd_zero _))
  refine ⟨m.primeFactorsList.length, ?_⟩
  rw [target_eq, hm]
  exact congrArg ((2 ^ r + 2) * 4 * ·)
    (Nat.eq_prime_pow_of_unique_prime_dvd hm0 (residual_three hr h6 hm))

namespace Band

open Nat

/-! ## The exact obstruction at 3 -/

lemma lte {r : ℕ} (hr : 0 < r) (he : r % 2 = 0) :
    (2 ^ r - 1).factorization 3 = 1 + r.factorization 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero he
  have hu₀ : u ≠ 0 := by omega
  have h := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) (by decide) hu₀
  rw [one_pow, show 4 - 1 = 3 by rfl, padicValNat.self (by decide)] at h
  rw [hu, pow_mul, Nat.factorization_mul (by decide) hu₀, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2), zero_add,
    Nat.factorization_def _ prime_three, Nat.factorization_def _ prime_three]
  exact h

lemma choose_four_product (a : ℕ) :
    (a + 1).choose 4 * 24 = (a + 1) * a * (a - 1) * (a - 2) := by
  have h₄ := Nat.choose_succ_right_eq (a + 1) 3
  have h₃ := Nat.choose_succ_right_eq (a + 1) 2
  have h₂ := Nat.choose_succ_right_eq (a + 1) 1
  simp only [Nat.choose_one_right, Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at h₄ h₃ h₂
  calc
    _ = (a + 1).choose 4 * 4 * 3 * 2 := by ring
    _ = _ := by
      rw [h₄, mul_right_comm _ (a - 2) 3, h₃]
      rw [mul_right_comm _ (a - 2) 2, mul_right_comm _ (a - 1) 2, h₂]

lemma choose_four_val {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) :
    ((2 ^ r + 1).choose 4).factorization 3 = r.factorization 3 := by
  have hl := lower_bound hr h6
  have hu := mod_nine h6
  have h₁ : ¬3 ∣ 2 ^ r + 1 := by omega
  have h₂ : ¬3 ∣ 2 ^ r := by omega
  have h₃ : ¬3 ∣ 2 ^ r - 2 := by omega
  have h24 : (24 : ℕ).factorization 3 = 1 := by
    rw [show 24 = 3 * 8 by rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 8),
      Nat.Prime.factorization prime_three]
    simp
  have hh := congrArg (fun n : ℕ => n.factorization 3) (choose_four_product (2 ^ r))
  rw [Nat.factorization_mul (choose_ne_zero (by omega)) (by decide),
    Nat.factorization_mul (mul_ne_zero (by positivity) (by omega)) (by omega),
    Nat.factorization_mul (by positivity) (by omega),
    Nat.factorization_mul (by positivity) (by positivity)] at hh
  simp only [Finsupp.add_apply, h24, Nat.factorization_eq_zero_of_not_dvd h₁,
    Nat.factorization_eq_zero_of_not_dvd h₂, Nat.factorization_eq_zero_of_not_dvd h₃,
    lte hr (show r % 2 = 0 by omega)] at hh
  omega

/-- A witness in the central band whose shifted coefficient is prime to 3. -/
def witness (r k : ℕ) : Prop := valid r k ∧ ¬3 ∣ (2 ^ r + 1).choose (k - 1)

lemma exact_of_witness {r k : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) (hw : witness r k) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 := by
  obtain ⟨t, ht⟩ := gcdCoprimeBand_two_pow_add_two_up_to_three r hr h6
  cases t with
  | zero => simpa using ht
  | succ t =>
    have hd : (2 ^ r + 2) * 3 ∣ gcdCoprimeBand (2 ^ r + 2) := by
      rw [ht, target_eq, mul_assoc]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _)
    exact (hw.2 (residual_dvd hr h6 hd hw.1)).elim

lemma witness_of_exact {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    (he : gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8) :
    ∃ k, witness r k := by
  by_contra! h
  have hd : (2 ^ r + 2) * 3 ∣ gcdCoprimeBand (2 ^ r + 2) := by
    apply (band_dvd hr h6).mpr
    intro k hk
    have hc := hk.2.2.mul_left (hk.2.2.of_dvd_left (three_dvd h6))
    apply hc.dvd_of_dvd_mul_right
    rw [← binom_identity (lt_trans (by decide) hk.1)]
    apply Nat.mul_dvd_mul_left
    by_contra hn
    exact h k ⟨hk, hn⟩
  rw [he, target_eq] at hd
  exact (by decide : ¬3 ∣ 4) (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd)

end Band

/-- The undetermined factor divides the 3-part of the exponent. -/
theorem gcdCoprimeBand_two_pow_add_two_bounded (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0) :
    ∃ t ≤ r.factorization 3, gcdCoprimeBand (2 ^ r + 2) = (2 ^ (r + 2) + 8) * 3 ^ t := by
  obtain ⟨t, ht⟩ := gcdCoprimeBand_two_pow_add_two_up_to_three r hr h6
  refine ⟨t, ?_, ht⟩
  have hd : (2 ^ r + 2) * 3 ^ t ∣ gcdCoprimeBand (2 ^ r + 2) := by
    rw [ht, target_eq, mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  rw [← choose_four_val hr h6]
  have hl := lower_bound hr h6
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.choose_ne_zero (by omega))).mp
    (residual_dvd hr h6 hd (valid_five hr h6))

/-- The valuation at each prime other than 3 agrees with the conjecture. -/
theorem gcdCoprimeBand_two_pow_add_two_factorization (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    {q : ℕ} (hq : q.Prime) (hne : q ≠ 3) :
    (gcdCoprimeBand (2 ^ r + 2)).factorization q = (2 ^ (r + 2) + 8).factorization q := by
  obtain ⟨t, ht⟩ := gcdCoprimeBand_two_pow_add_two_up_to_three r hr h6
  have hnd : ¬ q ∣ 3 ^ t := fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd))
  rw [ht, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

namespace Band

open Nat

lemma lucas_step (n k : ℕ) :
    ¬3 ∣ n.choose k ↔ k % 3 ≤ n % 3 ∧ ¬3 ∣ (n / 3).choose (k / 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 3)
  rw [h.dvd_iff (dvd_refl 3), prime_three.dvd_mul, not_or]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h => le_of_not_gt fun hlt => h (by rw [choose_eq_zero_of_lt hlt]; exact dvd_zero _),
    fun hle => not_dvd_choose_of_lt prime_three hle (by omega)⟩

lemma lucas_digits (n k : ℕ) :
    ¬3 ∣ n.choose k ↔ ∀ i : ℕ, k / 3 ^ i % 3 ≤ n / 3 ^ i % 3 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hk : k = 0
    · simp [hk, prime_three.not_dvd_one]
    rw [lucas_step, ih (k / 3) (by omega)]
    constructor
    · rintro ⟨h₀, h⟩ (_ | i)
      · simpa using h₀
      · simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using h i
    · intro h
      refine ⟨by simpa using h 0, fun i => ?_⟩
      simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using h (i + 1)

/-- A finite test for a ternary subword of a given length. -/
def fits : ℕ → ℕ → ℕ → Bool
  | 0, _, k => k == 0
  | d + 1, n, k => decide (k % 3 ≤ n % 3) && fits d (n / 3) (k / 3)

lemma fits_correct (d n k : ℕ) (h : fits d (n % 3^d) k) : ¬3 ∣ n.choose k := by
  induction d generalizing n k with
  | zero =>
    simp only [fits, beq_iff_eq] at h
    rw [h, Nat.choose_zero_right]
    exact prime_three.not_dvd_one
  | succ d ih =>
    rw [fits, Bool.and_eq_true, decide_eq_true_eq, Nat.pow_succ',
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
    exact (lucas_step n k).mpr ⟨h.1, ih _ _ h.2⟩

lemma witness_of_prefix {r k d v : ℕ} (hk : 2 < k) (hu : k < 2 ^ r)
    (hc : (2 ^ r + 2).Coprime k) (hm : 2 ^ r ≡ v [MOD 3 ^ d])
    (hf : fits d ((v + 1) % 3 ^ d) (k - 1)) : witness r k := by
  refine ⟨⟨hk, hu, hc⟩, fits_correct d _ _ ?_⟩
  rw [show (2 ^ r + 1) % 3 ^ d = (v + 1) % 3 ^ d from hm.add_right 1]
  exact hf

end Band

/-- Exactness is equivalent to an explicit ternary subword condition. -/
theorem gcdCoprimeBand_two_pow_add_two_iff (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 ↔
      ∃ k : ℕ, 2 < k ∧ k < 2 ^ r ∧ (2 ^ r + 2).Coprime k ∧
        ∀ i : ℕ, (k - 1) / 3 ^ i % 3 ≤ (2 ^ r + 1) / 3 ^ i % 3 := by
  constructor
  · intro he
    obtain ⟨k, ⟨hk, hu, hc⟩, hv⟩ := witness_of_exact hr h6 he
    exact ⟨k, hk, hu, hc, (lucas_digits _ _).mp hv⟩
  · rintro ⟨k, hk, hu, hc, hv⟩
    exact exact_of_witness hr h6 (k := k) ⟨⟨hk, hu, hc⟩, (lucas_digits _ _).mpr hv⟩

namespace Band

open Nat

/-! ## A moving witness and the least prime factor of r − 1 -/

/-- One more than the 3-adic valuation of r indexes the first nonzero
ternary digit of 2^r − 1. -/
def first (r : ℕ) : ℕ := 3 ^ (r.factorization 3 + 1)

lemma first_le {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) : 2 * first r ≤ 3 * r := by
  have hc : Nat.Coprime 2 (3 ^ r.factorization 3) :=
    (show Nat.Coprime 2 3 by decide).pow_right _
  have hd : 2 * 3 ^ r.factorization 3 ∣ r :=
    hc.mul_dvd_of_dvd_of_dvd (by omega)
      ((prime_three.pow_dvd_iff_le_factorization hr.ne').mpr le_rfl)
  have := Nat.le_of_dvd hr hd
  unfold first
  rw [pow_succ]
  omega

lemma first_small {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) : first r + 2 < 2 ^ r := by
  have h := first_le hr h6
  have hl : r - 2 < 2 ^ (r - 2) := Nat.lt_two_pow_self
  have he : 2 ^ r = 2 ^ (r - 2) * 4 := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  omega

lemma first_lucas {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) :
    ¬3 ∣ (2 ^ r + 1).choose (first r + 1) := by
  have hl := lower_bound hr h6
  have hf : 3 ≤ first r := Nat.le_self_pow (by omega : r.factorization 3 + 1 ≠ 0) _
  have hd : first r ∣ 2 ^ r - 1 := by
    unfold first
    rw [prime_three.pow_dvd_iff_le_factorization (by omega), lte hr (by omega)]
    omega
  obtain ⟨m, hm⟩ := hd
  have hnd : ¬3 ∣ m := by
    intro h
    have hd' : 3 ^ (r.factorization 3 + 1 + 1) ∣ 2 ^ r - 1 := by
      rw [hm, pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    rw [prime_three.pow_dvd_iff_le_factorization (by omega), lte hr (by omega)] at hd'
    omega
  have hd3 : 3 ∣ first r := dvd_pow_self _ (by omega : r.factorization 3 + 1 ≠ 0)
  have hb : (2 ^ r + 1) / first r = m := by
    rw [show 2 ^ r + 1 = 2 + first r * m by omega, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hlt := mod_nine h6
  rw [lucas_step]
  refine ⟨by omega, ?_⟩
  rw [show (first r + 1) / 3 = 3 ^ (r.factorization 3) by
    unfold first
    rw [pow_succ, add_comm, Nat.add_mul_div_right _ _ (by decide)]
    simp]
  rw [(choose_pow_mod prime_three _ _).dvd_iff (dvd_refl 3), Nat.div_div_eq_div_mul,
    ← Nat.pow_succ', ← show first r = 3 ^ (r.factorization 3 + 1) from rfl, hb]
  exact hnd

lemma minus_two_order {r q : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    (hq : q.Prime) (h₂ : q ≠ 2) (hd : q ∣ 2 ^ r + 2) :
    orderOf (-(2 : ZMod q)) ∣ r - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hq₂ : (2 : ZMod q) ≠ 0 := by
    have h : ¬q ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hq prime_two).mp h₂
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  apply orderOf_dvd_of_pow_eq_one
  apply mul_left_cancel₀ hq₂
  rw [(show Odd (r - 1) by rw [Nat.odd_iff]; omega).neg_pow, mul_neg, ← _root_.pow_succ',
    Nat.sub_add_cancel hr, mul_one]
  exact neg_eq_of_add_eq_zero_right he

/-- For q > 3 dividing the row, the order of −2 is a nontrivial odd
divisor of both r−1 and q−1. In particular q ≥ 2 · minFac(r−1) + 1. -/
lemma prime_size {r q : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    (hq : q.Prime) (h₂ : q ≠ 2) (h₃ : q ≠ 3) (hd : q ∣ 2 ^ r + 2) :
    2 * (r - 1).minFac < q := by
  let _ : Fact q.Prime := ⟨hq⟩
  let d := orderOf (-(2 : ZMod q))
  have hd₁ := minus_two_order hr h6 hq h₂ hd
  have h0 : d ≠ 0 := by
    change d ∣ r - 1 at hd₁
    intro h
    rw [h, zero_dvd_iff] at hd₁
    omega
  have h1 : d ≠ 1 := by
    intro h
    have he := orderOf_eq_one_iff.mp h
    have hz : (3 : ZMod q) = 0 := by linear_combination -he
    have hh : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz)
    exact h₃ ((Nat.prime_dvd_prime_iff_eq hq prime_three).mp hh)
  have hmin := Nat.minFac_le_of_dvd (m := d) (by omega) hd₁
  have hq₂ : (2 : ZMod q) ≠ 0 := by
    have h : ¬q ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hq prime_two).mp h₂
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h
  have hdiv : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr hq₂))
  have hoc : Nat.Coprime 2 d :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : (r - 1) % 2 = 1))).of_dvd_right hd₁
  have hq' := hq.two_le
  have heven := even_iff_two_dvd.mp (hq.even_sub_one h₂)
  have := Nat.le_of_dvd (by omega : 0 < q - 1) (hoc.mul_dvd_of_dvd_of_dvd heven hdiv)
  omega

end Band

theorem gcdCoprimeBand_two_pow_add_two_of_first (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (hc : (2 ^ r + 2).Coprime (3 ^ (r.factorization 3 + 1) + 2)) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 := by
  refine exact_of_witness hr h6 (k := first r + 2)
    ⟨⟨by have : 0 < first r := by unfold first; positivity
         omega, first_small hr h6, hc⟩, ?_⟩
  exact first_lucas hr h6

theorem gcdCoprimeBand_two_pow_add_two_of_minFac (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (hmin : 3 ^ (r.factorization 3 + 1) + 2 ≤ 2 * (r - 1).minFac) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 := by
  apply gcdCoprimeBand_two_pow_add_two_of_first r hr h6
  apply Nat.coprime_of_dvd
  intro q hq hd hk
  have h₂ : q ≠ 2 := by
    rintro rfl
    have ho := Nat.odd_iff.mp (show Odd (3 ^ (r.factorization 3 + 1)) from (show Odd (3 : ℕ) by decide).pow)
    omega
  have h₃ : q ≠ 3 := by
    rintro rfl
    have hv := dvd_pow_self 3 (by omega : r.factorization 3 + 1 ≠ 0)
    omega
  have := prime_size hr h6 hq h₂ h₃ hd
  exact this.not_ge ((Nat.le_of_dvd (by positivity) hk).trans hmin)

namespace Band

lemma coprime_29 {r : ℕ} (h6 : r % 6 = 0) : (2 ^ r + 2).Coprime 29 := by
  have h : ∀ a : Fin 28, a.val % 2 = 0 → (2 ^ a.val + 2).Coprime 29 := by decide +kernel
  have hm := (power_mod (r := r) (by decide : 2 ^ 28 ≡ 1 [MOD 29])).add_right 2
  rw [Nat.coprime_iff_gcd_eq_one, hm.gcd_eq]
  exact h ⟨r % 28, by omega⟩ (show r % 28 % 2 = 0 by omega)

lemma coprime_19 {r : ℕ} (h6 : r % 6 = 0) : (2 ^ r + 2).Coprime 19 := by
  have h : ∀ a : Fin 18, a.val % 6 = 0 → (2 ^ a.val + 2).Coprime 19 := by decide +kernel
  have hm := (power_mod (r := r) (by decide : 2 ^ 18 ≡ 1 [MOD 19])).add_right 2
  rw [Nat.coprime_iff_gcd_eq_one, hm.gcd_eq]
  exact h ⟨r % 18, by omega⟩ (show r % 18 % 6 = 0 by omega)

lemma coprime_11 {r : ℕ} (h10 : r % 10 ≠ 6) : (2 ^ r + 2).Coprime 11 := by
  have h : ∀ a : Fin 10, a.val ≠ 6 → (2 ^ a.val + 2).Coprime 11 := by decide +kernel
  have hm := (power_mod (r := r) (by decide : 2 ^ 10 ≡ 1 [MOD 11])).add_right 2
  rw [Nat.coprime_iff_gcd_eq_one, hm.gcd_eq]
  exact h ⟨r % 10, by omega⟩ h10

def smallIndex (a : ℕ) : ℕ := if a = 24 then 11 else if a = 48 then 19 else 29

lemma small_index_fits (a : Fin 54) (h6 : a.val % 6 = 0) (ha : a.val ≠ 0) :
    fits 4 ((2 ^ a.val + 1) % 3 ^ 4) (smallIndex a.val - 1) := by
  revert a
  decide +kernel

end Band

/-- A short certificate covering 39 of the 45 admissible classes modulo 270. -/
theorem gcdCoprimeBand_two_pow_add_two_mod270 (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (h54 : r % 54 ≠ 0) (h270 : r % 270 ≠ 186) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 := by
  have hl := lower_bound hr h6
  have hf := small_index_fits ⟨r % 54, by omega⟩ (show r % 54 % 6 = 0 by omega) h54
  have hm := power_mod (r := r) (by decide : 2 ^ 54 ≡ 1 [MOD 3 ^ 4])
  apply exact_of_witness hr h6 (k := smallIndex (r % 54))
  refine witness_of_prefix ?_ ?_ ?_ hm hf
  · unfold smallIndex
    split_ifs <;> decide
  · unfold smallIndex
    split_ifs <;> omega
  · unfold smallIndex
    split_ifs with h
    · apply coprime_11
      omega
    · exact coprime_19 h6
    · exact coprime_29 h6

/-- In particular the conjectured equality holds whenever r − 1 is prime. -/
theorem gcdCoprimeBand_two_pow_add_two_of_prime (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (hp : (r - 1).Prime) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 := by
  by_cases h : r = 6
  · exact gcdCoprimeBand_two_pow_add_two_mod270 r hr h6 (by omega) (by omega)
  apply gcdCoprimeBand_two_pow_add_two_of_minFac r hr h6
  rw [hp.minFac_eq]
  have := first_le hr h6
  unfold first at this
  omega

/-! ## Certifying large sets of exponents by ternary lifting

The data for each digit specify candidate indices and a search hint.
No primality assumption or correctness assumption on the data is needed.
The kernel checks each coprimality certificate and each digit comparison.
-/

namespace Band

open Nat

/-- Repeated squaring. The fuel only controls when to fall back on ordinary
exponentiation, so correctness does not require a bound on the exponent. -/
def modPower (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, n => a ^ n % m
  | s + 1, n =>
    if n = 0 then 1 % m
    else ((modPower a m s (n / 2)) ^ 2 * a ^ (n % 2)) % m

lemma modPower_eq (a m s n : ℕ) : modPower a m s n = a ^ n % m := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    rw [modPower]
    split
    · subst n
      simp
    · have h : modPower a m s (n / 2) ≡ a ^ (n / 2) [MOD m] := by
        rw [ih]
        exact Nat.mod_mod _ _
      have h' := (h.pow 2).mul_right (a ^ (n % 2))
      rw [← pow_mul, ← pow_add, show n / 2 * 2 + n % 2 = n by omega] at h'
      exact h'

/-- A pair (a,e) certifies that a is coprime to every row in question.
Modulo a, the residue b = (−2)^e is a sixth root of unity, and b−1 is
invertible. Modulo a common prime divisor, the order of −2 would also
divide r−1, which is prime to six. -/
def safeFactor (z : ℕ × ℕ) : Bool :=
  let a := z.1
  let b := modPower (a - 2) a 72 z.2
  decide (2 < a ∧ a % 2 = 1 ∧ b ^ 6 % a = 1 ∧ Nat.gcd (b + a - 1) a = 1)

lemma safeFactor_sound {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    {z : ℕ × ℕ} (h : safeFactor z) : (2 ^ r + 2).Coprime z.1 := by
  obtain ⟨a, e⟩ := z
  let b := modPower (a - 2) a 72 e
  change decide (2 < a ∧ a % 2 = 1 ∧ b ^ 6 % a = 1 ∧ Nat.gcd (b + a - 1) a = 1) = true at h
  obtain ⟨ha, ho, hpow, hg⟩ := of_decide_eq_true h
  change (2 ^ r + 2).Coprime a
  apply Nat.coprime_of_dvd
  intro q hq hd hqa
  let _ : Fact q.Prime := ⟨hq⟩
  have h₂ : q ≠ 2 := by rintro rfl; omega
  have hqa' := (ZMod.natCast_eq_zero_iff a q).mpr hqa
  have hb : (b : ZMod q) = (-(2 : ZMod q)) ^ e := by
    have hm : b ≡ (a - 2) ^ e [MOD a] := by
      unfold b
      rw [modPower_eq]
      exact Nat.mod_mod _ _
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hqa), Nat.cast_pow,
      Nat.cast_sub ha.le, hqa', zero_sub, Nat.cast_ofNat]
  have hpow' : b ^ 6 ≡ 1 [MOD a] := by
    change b ^ 6 % a = 1 % a
    rw [hpow, Nat.mod_eq_of_lt (by omega)]
  have hqpow := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hpow'.of_dvd hqa)
  rw [Nat.cast_pow, Nat.cast_one, hb, ← pow_mul, mul_comm] at hqpow
  have hc : (r - 1).Coprime 6 := by
    have hm : r - 1 ≡ 5 [MOD 6] := by change (r - 1) % 6 = 5 % 6; omega
    exact hm.gcd_eq.trans (by decide)
  have hd' := minus_two_order hr h6 hq h₂ hd
  have hd'' : orderOf (-(2 : ZMod q)) ∣ e :=
    (hc.of_dvd_left hd').dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hqpow)
  have hb' : (b : ZMod q) = 1 := hb.trans (orderOf_dvd_iff_pow_eq_one.mp hd'')
  have hq₁ : q ∣ b + a - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by omega), Nat.cast_add, hb', hqa', Nat.cast_one, add_zero, sub_self]
  exact hq.not_dvd_one (hg ▸ Nat.dvd_gcd hq₁ hqa)

abbrev Candidate := List (ℕ × ℕ)

def index (c : Candidate) : ℕ := (c.map Prod.fst).prod

def certified (c : Candidate) : Bool :=
  c.all safeFactor && decide (index c < 2 ^ 72)

lemma index_coprime {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    {c : Candidate} (h : c.all safeFactor) : (2 ^ r + 2).Coprime (index c) := by
  induction c with
  | nil => simp [index]
  | cons z c ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact (safeFactor_sound hr h6 h.1).mul_right (ih h.2)

/-- The short cases permit a uniform upper bound on all lifted indices. -/
lemma small_r {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0) (hs : r < 72) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 := by
  by_cases h : r = 54
  · subst r
    exact exact_of_witness hr h6 (k := 83)
      (witness_of_prefix (d := 5) (v := 2 ^ 54) (by decide) (by decide) (by decide)
        (Nat.ModEq.refl _) (by decide +kernel))
  exact gcdCoprimeBand_two_pow_add_two_mod270 r hr h6 (by omega) (by omega)

/-- A counterexample with an exponent in the range handled by the lifting
argument. -/
structure Miss (r : ℕ) : Prop where
  large : 72 ≤ r
  six : r % 6 = 0
  ne : gcdCoprimeBand (2 ^ r + 2) ≠ 2 ^ (r + 2) + 8

/-- Delete a string of low zeros from the lower index in Lucas's theorem. -/
lemma skip_zeros (n k j : ℕ) (h : k % 3 ^ j = 0)
    (hk : ¬3 ∣ (n / 3 ^ j).choose (k / 3 ^ j)) : ¬3 ∣ n.choose k := by
  induction j generalizing n k with
  | zero => simpa using hk
  | succ j ih =>
    rw [Nat.pow_succ'] at h hk
    rw [lucas_step]
    have hm : k % 3 = 0 := by rw [← Nat.mod_mul_right_mod k 3 (3 ^ j), h]
    refine ⟨by omega, ih (n / 3) (k / 3) ?_ ?_⟩
    · rw [← Nat.mod_mul_right_div_self, h]
    · simpa only [Nat.div_div_eq_div_mul] using hk

/-- Apply a digit test to a prefix instead of the entire row. -/
lemma prefix_sound (n k d : ℕ) (h : ¬3 ∣ (n % 3 ^ d).choose k) : ¬3 ∣ n.choose k := by
  induction d generalizing n k with
  | zero =>
    have hk : k = 0 := by
      by_contra! hn
      rw [pow_zero, Nat.mod_one, Nat.choose_eq_zero_of_lt (by omega)] at h
      exact h (dvd_zero _)
    rw [hk, Nat.choose_zero_right]
    exact prime_three.not_dvd_one
  | succ d ih =>
    rw [lucas_step, Nat.pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
    exact (lucas_step n k).mpr ⟨h.1, ih _ _ h.2⟩

/-- Each list entry says how many zeros to skip before checking one digit.
These hints need not be trusted. The test verifies every skipped zero. -/
def sparse : List ℕ → ℕ → ℕ → Bool
  | [], _, k => k == 0
  | i :: t, n, k =>
    decide (k % 3 ^ i = 0 ∧ k / 3 ^ i % 3 ≤ n / 3 ^ i % 3) &&
      sparse t (n / 3 ^ (i + 1)) (k / 3 ^ (i + 1))

lemma sparse_sound (is : List ℕ) (n k : ℕ) (h : sparse is n k) : ¬3 ∣ n.choose k := by
  induction is generalizing n k with
  | nil =>
    rw [sparse, beq_iff_eq] at h
    rw [h, Nat.choose_zero_right]
    exact prime_three.not_dvd_one
  | cons i t ih =>
    rw [sparse, Bool.and_eq_true, decide_eq_true_eq] at h
    apply skip_zeros n k i h.1.1
    rw [lucas_step, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
    exact ⟨h.1.2, ih _ _ h.2⟩

abbrev Choice := Candidate × List ℕ
abbrev Layer := List Choice × ℕ

/-- A zero next digit is retained. For the two other lifts, try a certified
index and retain every prefix for which the test fails. -/
def liftRow (d a : ℕ) (c : Choice) : List ℕ :=
  let k := index c.1
  a :: [a + 3 ^ d, a + 2 * 3 ^ d].filter fun y =>
    !(decide (2 < k) && sparse c.2 ((y + 1) % 3 ^ (d + 1)) (k - 1))

/-- Each byte of the hint selects the candidate for one surviving prefix.
An out-of-range choice defaults to index 1, which cannot discard a row. -/
def nextRows (d : ℕ) (cs : List Choice) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: xs, hint =>
    liftRow d a (cs.getD (hint % 256) ([], [])) ++ nextRows d cs xs (hint / 256)

def descend : List Layer → ℕ → List ℕ → List ℕ
  | [], _, xs => xs
  | (cs, h) :: t, d, xs => descend t (d + 1) (nextRows d cs xs h)

lemma liftRow_sound {r : ℕ} (h : Miss r) (d : ℕ) {c : Choice} (hc : certified c.1) :
    2 ^ r % 3 ^ (d + 1) ∈ liftRow d (2 ^ r % 3 ^ d) c := by
  have hr : 0 < r := lt_of_lt_of_le (by decide) h.large
  by_cases he : 2 ^ r % 3 ^ (d + 1) = 2 ^ r % 3 ^ d
  · exact List.mem_cons.mpr (Or.inl he)
  apply List.mem_cons_of_mem
  apply List.mem_filter.mpr
  constructor
  · rw [pow_succ, Nat.mod_mul] at he ⊢
    rcases show (2 ^ r / 3 ^ d) % 3 = 0 ∨ (2 ^ r / 3 ^ d) % 3 = 1 ∨
        (2 ^ r / 3 ^ d) % 3 = 2 by omega with e | e | e <;> simp [e, mul_comm] at he ⊢
  · rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro htest
    rw [Bool.and_eq_true, decide_eq_true_eq] at htest
    rw [certified, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hu := hc.2.trans_le (Nat.pow_le_pow_right (by decide) h.large)
    apply h.ne
    apply exact_of_witness hr h.six (k := index c.1)
    refine ⟨⟨htest.1, hu, index_coprime hr h.six hc.1⟩, prefix_sound _ _ (d + 1) ?_⟩
    rw [Nat.mod_add_mod] at htest
    exact sparse_sound _ _ _ htest.2

lemma nextRows_sound {r : ℕ} (h : Miss r) (d : ℕ) {cs : List Choice}
    (hc : cs.all (fun c => certified c.1)) {xs : List ℕ} (hx : 2 ^ r % 3 ^ d ∈ xs) (hint : ℕ) :
    2 ^ r % 3 ^ (d + 1) ∈ nextRows d cs xs hint := by
  induction xs generalizing hint with
  | nil => contradiction
  | cons a xs ih =>
    rw [nextRows, List.mem_append]
    rcases List.mem_cons.mp hx with he | he
    · subst a
      left
      apply liftRow_sound h
      by_cases hi : hint % 256 < cs.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact List.all_eq_true.mp hc _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (le_of_not_gt hi)]
        decide
    · exact Or.inr (ih he _)

lemma descend_sound {r : ℕ} (h : Miss r) (ls : List Layer)
    (hs : ls.all (fun z => z.1.all (fun c => certified c.1))) (d : ℕ) (xs : List ℕ)
    (hx : 2 ^ r % 3 ^ d ∈ xs) :
    2 ^ r % 3 ^ (d + ls.length) ∈ descend ls d xs := by
  induction ls generalizing d xs with
  | nil => exact hx
  | cons z ls ih =>
    obtain ⟨cs, hint⟩ := z
    rw [List.all_cons, Bool.and_eq_true] at hs
    rw [descend, List.length_cons, show d + (ls.length + 1) = d + 1 + ls.length by omega]
    exact ih hs.2 _ _ (nextRows_sound h d hs.1 hx hint)

lemma reduce_exponent {a b d : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hab : a ≤ b) (hm : 2 ^ a ≡ 2 ^ b [MOD 3 ^ (d + 1)]) :
    2 * 3 ^ d ∣ b - a := by
  by_cases he : a = b
  · simp [he]
  have hc : (3 ^ (d + 1)).Coprime (2 ^ a) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have hpow : 1 ≡ 2 ^ (b - a) [MOD 3 ^ (d + 1)] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hab]
    exact hm
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp hpow
  have hpos : 0 < b - a := by omega
  have hgt : 1 < 2 ^ (b - a) := one_lt_pow₀ (by decide) hpos.ne'
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (by omega), lte hpos (by omega)] at hd
  apply ((show Nat.Coprime 2 3 by decide).pow_right d).mul_dvd_of_dvd_of_dvd (by omega)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)

lemma exponent_modEq {a b d : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hm : 2 ^ a ≡ 2 ^ b [MOD 3 ^ (d + 1)]) : a ≡ b [MOD 2 * 3 ^ d] := by
  rcases le_total a b with h | h
  · exact (Nat.modEq_iff_dvd' h).mpr (reduce_exponent ha hb h hm)
  · exact ((Nat.modEq_iff_dvd' h).mpr (reduce_exponent hb ha h hm.symm)).symm

lemma lifted {r d d' : ℕ} (h : Miss r) (ls : List Layer) (xs ys : List ℕ)
    (hx : 2 ^ r % 3 ^ d ∈ xs) (hlen : d + ls.length = d')
    (hc : ls.all (fun z => z.1.all (fun c => certified c.1)))
    (he : descend ls d xs = ys) : 2 ^ r % 3 ^ d' ∈ ys := by
  rw [← he, ← hlen]
  exact descend_sound h ls hc d xs hx

/-- Modular exponentiation recovers the surviving prefixes from the
exponent residues. LTE proves that the corresponding class is unique. -/
lemma exponent_list {r d : ℕ} (h : Miss r) (xs es : List ℕ)
    (hx : 2 ^ r % 3 ^ (d + 1) ∈ xs)
    (he : es.all (fun a => decide (a % 2 = 0 ∧ a < 2 * 3 ^ d)))
    (hcalc : xs = es.map (fun a => modPower 2 (3 ^ (d + 1)) 72 a)) :
    r % (2 * 3 ^ d) ∈ es := by
  rw [hcalc] at hx
  obtain ⟨a, ha, hm⟩ := List.mem_map.mp hx
  rw [modPower_eq] at hm
  obtain ⟨ha₂, ha'⟩ := of_decide_eq_true (List.all_eq_true.mp he a ha)
  have heq : r % (2 * 3 ^ d) = a % (2 * 3 ^ d) :=
    exponent_modEq (by have := h.six; omega) ha₂ hm.symm
  rwa [heq, Nat.mod_eq_of_lt ha']

/-! ## Why bounded lists of indices cannot finish the two remaining families

Along either progression, the initial ternary pattern can be followed by
arbitrarily many zeros. The argument below uses injectivity from LTE and
surjectivity of a self-map of a finite set. -/

lemma progression_mod (a i : ℕ) : 2 ^ (a + 270 * i) % 81 = 2 ^ a % 81 := by
  have h := (show 2 ^ 270 ≡ 1 [MOD 81] by decide +kernel).pow i
  rw [← pow_mul, one_pow] at h
  rw [pow_add]
  have h' := h.mul_left (2 ^ a)
  rw [mul_one] at h'
  exact h'

lemma progression_injective {a d i j : ℕ} (ha : a % 2 = 0) (hij : i ≤ j) (hj : j < 3 ^ d)
    (h : 2 ^ (a + 270 * i) ≡ 2 ^ (a + 270 * j) [MOD 3 ^ (d + 4)]) : i = j := by
  have hd := reduce_exponent (a := a + 270 * i) (b := a + 270 * j) (d := d + 3)
    (by omega) (by omega) (by omega) h
  have he : 2 * 3 ^ (d + 3) = 54 * 3 ^ d := by rw [pow_add]; ring
  rw [he, show a + 270 * j - (a + 270 * i) = 54 * (5 * (j - i)) by omega,
    Nat.mul_dvd_mul_iff_left (by decide)] at hd
  have hc := (show Nat.Coprime 3 5 by decide).pow_left d
  have hd' := hc.dvd_of_dvd_mul_left hd
  by_contra hne
  have := Nat.le_of_dvd (by omega : 0 < j - i) hd'
  omega

lemma realize_prefix (a d : ℕ) (ha : a % 2 = 0) :
    ∃ i : ℕ, 2 ^ (a + 270 * i) % 3 ^ (d + 4) = 2 ^ a % 81 := by
  let x (i : ℕ) := 2 ^ (a + 270 * i) % 3 ^ (d + 4)
  have hx (i : ℕ) : x i < 3 ^ d * 81 := by
    have h := Nat.mod_lt (2 ^ (a + 270 * i)) (by positivity : 0 < 3 ^ (d + 4))
    exact h.trans_le (by rw [pow_add]; exact le_rfl)
  have hm (i : ℕ) : x i % 81 = 2 ^ a % 81 := by
    unfold x
    rw [Nat.mod_mod_of_dvd _ (show 81 ∣ 3 ^ (d + 4) from
      Nat.pow_dvd_pow 3 (show 4 ≤ d + 4 by omega)), progression_mod]
  let f : Fin (3 ^ d) → Fin (3 ^ d) := fun i =>
    ⟨x i.val / 81, (Nat.div_lt_iff_lt_mul (by decide)).mpr (hx _)⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' : x i.val / 81 = x j.val / 81 := congrArg Fin.val he
    have heq : x i.val = x j.val := by have := hm i; have := hm j; omega
    apply Fin.ext
    rcases le_total i.val j.val with hij | hji
    · exact progression_injective ha hij j.isLt heq
    · exact (progression_injective ha hji i.isLt heq.symm).symm
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf ⟨0, by positivity⟩
  have he' : x i.val / 81 = 0 := congrArg Fin.val hi
  refine ⟨i.val, ?_⟩
  change x i.val = 2 ^ a % 81
  have := hm i.val
  omega

lemma small_index_bound {n k d : ℕ} (hk : k < 3 ^ d) (h : ¬3 ∣ n.choose k) :
    k ≤ n % 3 ^ d := by
  induction d generalizing n k with
  | zero => rw [pow_zero] at hk; omega
  | succ d ih =>
    rw [lucas_step] at h
    rw [pow_succ] at hk
    have hl := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr hk) h.2
    rw [Nat.pow_succ', Nat.mod_mul]
    omega

lemma small_witness_prefix {r k B a : ℕ} (h : witness r k) (hk : k ≤ B)
    (ha : a ≤ 10) (he : 2 ^ r % 3 ^ (B + 4) = a) :
    k - 1 ≤ a + 1 ∧ (k - 1) / 3 % 3 ≤ (a + 1) / 3 % 3 := by
  have hsize : B < 3 ^ (B + 4) :=
    Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) B).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hl : 81 ≤ 3 ^ (B + 4) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ B + 4 by omega)
  have he' : (2 ^ r + 1) % 3 ^ (B + 4) = a + 1 := by
    rw [← Nat.mod_add_mod, he, Nat.mod_eq_of_lt (by omega)]
  have hk' := small_index_bound (d := B + 4) (k := k - 1) (by omega) h.2
  rw [he'] at hk'
  have hu := (lucas_digits _ _).mp h.2 1
  have h9 : (2 ^ r + 1) % 9 = (a + 1) % 9 := by
    rw [← Nat.mod_mod_of_dvd _ (show 9 ∣ 3 ^ (B + 4) from
      Nat.pow_dvd_pow 3 (show 2 ≤ B + 4 by omega)), he']
  rw [pow_one, ← Nat.mod_mul_right_div_self (2 ^ r + 1) 3 3,
    show 3 * 3 = 9 from rfl, h9, Nat.mod_mul_right_div_self _ 3 3] at hu
  exact ⟨hk', hu⟩

end Band

/-- No bounded list of witness indices suffices on the multiples of 54. -/
theorem no_bounded_witness_mod54 (B : ℕ) :
    ∃ r : ℕ, 0 < r ∧ r % 54 = 0 ∧ ∀ k ≤ B, ¬Band.witness r k := by
  obtain ⟨i, hi⟩ := realize_prefix 270 B (by decide)
  rw [show 2 ^ 270 % 81 = 1 by decide +kernel] at hi
  refine ⟨270 + 270 * i, by omega, by omega, ?_⟩
  intro k hk hw
  have := small_witness_prefix hw hk (by decide : 1 ≤ 10) hi
  have hodd := Nat.odd_iff.mp (Nat.coprime_two_left.mp (hw.1.two_coprime (by omega)))
  have h3 := (Nat.prime_three.coprime_iff_not_dvd.mp
    (hw.1.2.2.of_dvd_left (three_dvd (by omega))))
  have := hw.1.1
  omega

/-- Even in the nonzero class 186 modulo 270, every bounded list of
witness indices misses some exponent. -/
theorem no_bounded_witness_mod270 (B : ℕ) :
    ∃ r : ℕ, r % 270 = 186 ∧ ∀ k ≤ B, ¬Band.witness r k := by
  obtain ⟨i, hi⟩ := realize_prefix 186 B (by decide)
  rw [show 2 ^ 186 % 81 = 10 by decide] at hi
  let r := 186 + 270 * i
  have hr : r % 270 = 186 := by unfold r; omega
  refine ⟨r, hr, ?_⟩
  intro k hk hw
  have := small_witness_prefix hw hk (by decide : 10 ≤ 10) hi
  have hodd := Nat.odd_iff.mp (Nat.coprime_two_left.mp (hw.1.two_coprime (by omega)))
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hw.1.2.2.of_dvd_left (three_dvd (by omega)))
  have hl := hw.1.1
  have htest : ∀ t : Fin 13, 2 < t.val → t.val % 2 = 1 → ¬3 ∣ t.val →
      (t.val - 1) / 3 % 3 ≤ 0 → t.val = 11 := by decide +kernel
  have hk11 : k = 11 := htest ⟨k, by omega⟩ hl hodd h3 this.2
  have hmod := (power_mod (r := r) (by decide : 2 ^ 10 ≡ 1 [MOD 11])).add_right 2
  rw [show r % 10 = 6 by omega] at hmod
  have hcop := hw.1.2.2
  rw [hk11, Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq] at hcop
  exact (by decide : Nat.gcd (2 ^ 6 + 2) 11 ≠ 1) hcop

namespace Band
open Nat

/-! ## The five batches of the certificate

The three rows above every prefix exhaust the possible next digits.
Each candidate is a list of pairs (factor, exponent) for `safeFactor`,
followed by zero-run lengths for `sparse`. The hexadecimal integer
selects candidates in increasing byte order, starting with the low byte.
After each batch the kernel checks the resulting list of surviving
prefixes. The intermediate lists keep memory use bounded. -/

/-- Candidates and hints for ternary positions 2 through 26. -/
def levels26 : List Layer :=
  [
    -- ternary position 2
    ([
      ([(19, 3)], [2])], 0x0),
    -- ternary position 3
    ([
      ([(29, 14)], [0, 2])], 0x0),
    -- ternary position 4
    ([
      ([(163, 27)], [4]),
      ([(7, 1), (13, 2)], [2, 1])], 0x100),
    -- ternary position 5
    ([
      ([(5, 2), (7, 1), (7, 1)], [0, 4])], 0x0),
    -- ternary position 6
    ([
      ([(1459, 81)], [6]),
      ([(811, 45)], [4, 1]),
      ([(739, 41)], [2, 3])], 0x20100),
    -- ternary position 7
    ([
      ([(5, 2), (5, 2), (5, 2), (5, 2), (7, 1)], [7]),
      ([(2917, 162)], [6, 0]),
      ([(2269, 378)], [4, 2]),
      ([(13, 2), (13, 2), (13, 2)], [2, 4])], 0x3020100),
    -- ternary position 8
    ([
      ([(13, 2), (673, 8)], [7, 0]),
      ([(23, 11), (317, 158)], [6, 1]),
      ([(7, 1), (13, 2), (73, 3)], [4, 3]),
      ([(6571, 219)], [2, 5])], 0x3020100ff),
    -- ternary position 9
    ([
      ([(5, 2), (31, 5), (127, 7)], [0, 8])], 0x0),
    -- ternary position 10
    ([
      ([(7, 1), (7, 1), (13, 2), (103, 17)], [8, 1]),
      ([(59779, 3321)], [6, 3]),
      ([(29, 14), (2039, 1019)], [4, 5])], 0xff0201ff0000ff),
    -- ternary position 11
    ([
      ([(13, 2), (18169, 757)], [10, 0]),
      ([(183709, 30618)], [8, 2]),
      ([(5, 2), (13, 2), (31, 5), (89, 11)], [7, 3]),
      ([(13, 2), (13633, 284)], [4, 6]),
      ([(17, 4), (17, 4), (613, 102)], [2, 8])], 0x4040403ff02020201010000ff),
    -- ternary position 12
    ([
      ([(7, 1), (7, 1), (14461, 2410)], [11, 0]),
      ([(1121933, 560966)], [0, 9, 1]),
      ([(649541, 324770)], [0, 9, 1]),
      ([(53, 26), (10151, 5075)], [8, 3]),
      ([(29, 14), (18401, 920)], [7, 4]),
      ([(19, 3), (37, 6), (757, 126)], [6, 5]),
      ([(5, 2), (212593, 17716)], [0, 3, 7]),
      ([(13, 2), (81761, 20440)], [0, 1, 9]),
      ([(19, 3), (31079, 15539)], [0, 1, 7, 1])], 0x8080706050505040404030302010000ff),
    -- ternary position 13
    ([
      ([(5, 2), (5, 2), (63773, 31886)], [0, 12])], 0x0),
    -- ternary position 14
    ([
      ([(5314411, 885735)], [12, 1]),
      ([(4960117, 118098)], [11, 2]),
      ([(7, 1), (13, 2), (13, 2), (4093, 682)], [10, 3]),
      ([(31, 5), (154501, 25750)], [8, 5]),
      ([(13, 2), (368089, 30674)], [7, 6]),
      ([(4783699, 88587)], [6, 7]),
      ([(7, 1), (13, 2), (52561, 292)], [4, 9]),
      ([(373, 62), (12823, 2137)], [2, 11])], 0x70707070606050505040404030302020201010000ff),
    -- ternary position 15
    ([
      ([(14348909, 7174454)], [0, 14])], 0x0),
    -- ternary position 16
    ([
      ([(86093443, 14348907)], [16]),
      ([(7, 1), (13, 2), (47, 23), (53, 26), (211, 35)], [14, 1]),
      ([(4759, 793), (9157, 218)], [12, 3]),
      ([(13, 2), (3324913, 277076)], [11, 4]),
      ([(7, 1), (13, 2), (73, 3), (6481, 135)], [8, 7]),
      ([(43048909, 88578)], [7, 8]),
      ([(17, 4), (631, 15), (4013, 2006)], [6, 9]),
      ([(3767, 1883), (11443, 1907)], [0, 1, 7, 5])], 0x70702000200060606050505040400020003030202010100),
    -- ternary position 17
    ([
      ([(258280327, 4782969)], [17]),
      ([(133923133, 22320522)], [14, 2]),
      ([(5, 2), (7, 1), (31, 5), (119513, 29878)], [12, 4]),
      ([(181, 30), (715439, 357719)], [0, 10, 5]),
      ([(9601, 400), (13463, 6731)], [0, 9, 6]),
      ([(13, 2), (3037, 506), (3271, 545)], [7, 9]),
      ([(5, 2), (13, 2), (17, 4), (19, 3), (6151, 1025)], [4, 12]),
      ([(137, 34), (163, 27), (5783, 2891)], [2, 14])], 0x707070707060606030000050505000004040200000300020201010000),
    -- ternary position 18
    ([
      ([(7, 1), (73794379, 12299063)], [17, 0]),
      ([(19, 3), (241, 4), (94009, 7834)], [16, 1]),
      ([(3109, 74), (126151, 21025)], [14, 3]),
      ([(2617, 218), (148243, 24707)], [12, 5]),
      ([(7, 1), (17, 4), (191, 95), (17053, 2842)], [11, 6]),
      ([(8599, 1433), (45061, 7510)], [10, 7]),
      ([(7, 1), (7, 1), (17, 4), (930197, 465098)], [8, 9]),
      ([(269, 134), (1440233, 360058)], [7, 10]),
      ([(387421219, 21523401)], [6, 11]),
      ([(774841061, 77484106)], [0, 3, 13]),
      ([(13, 2), (59603153, 7450394)], [0, 1, 15])], 0x50503010a0301090808080808070707000600ff0505050505050504040403030202010100ff),
    -- ternary position 19
    ([
      ([(97, 8), (1129, 94), (10613, 5306)], [0, 18])], 0x0),
    -- ternary position 20
    ([
      ([(58027, 9671), (60089, 7511)], [0, 19])], 0x0),
    -- ternary position 21
    ([
      ([(5, 2), (1709, 122), (1224149, 612074)], [0, 20])], 0x0),
    -- ternary position 22
    ([
      ([(63149539709, 31574769854)], [0, 17, 3]),
      ([(32155900589, 2296850042)], [0, 17, 3]),
      ([(13, 2), (19, 3), (127571659, 21261943)], [17, 4]),
      ([(17, 4), (829, 138), (2229767, 159269)], [16, 5]),
      ([(7, 1), (13, 2), (3373, 562), (102253, 17042)], [14, 7]),
      ([(349, 58), (89918599, 14986433)], [12, 9]),
      ([(13, 2), (2413941289, 100580887)], [11, 10]),
      ([(31768486661, 15884243330)], [0, 7, 9, 3]),
      ([(19, 3), (1651635407, 825817703)], [0, 7, 13]),
      ([(97, 8), (149, 74), (2171249, 542812)], [7, 14]),
      ([(31, 5), (1012292269, 168715378)], [6, 15]),
      ([(31381059691, 1046035323)], [4, 17]),
      ([(97, 8), (383, 191), (1689379, 281563)], [0, 1, 19]),
      ([(17, 4), (1845948157, 307658026)], [0, 1, 7, 11])], 0xd0d05030c0c0b0b0b0b0a0a0a0a0a090909080808020707ff03ff05030302ff060606050504040303020100ff),
    -- ternary position 23
    ([
      ([(37, 6), (397, 22), (2161, 180), (4943, 2471)], [0, 21, 0]),
      ([(31, 5), (5953, 496), (682289, 170572)], [0, 17, 3, 0]),
      ([(29, 14), (31, 5), (5087, 2543), (41341, 6890)], [18, 4]),
      ([(1511, 755), (62390681, 458755)], [17, 5]),
      ([(98321, 12290), (957557, 478778)], [14, 8]),
      ([(7, 1), (9109, 506), (1476463, 18929)], [12, 10]),
      ([(5, 2), (5, 2), (3765734239, 627622373)], [11, 11]),
      ([(13, 2), (7241787529, 31762226)], [10, 12]),
      ([(7, 1), (19, 3), (1021, 170), (1386569, 346642)], [0, 7, 14]),
      ([(47, 23), (2670728617, 222560718)], [0, 7, 13, 0]),
      ([(292363, 48727), (323333, 161666)], [0, 7, 9, 4]),
      ([(239, 119), (787809037, 131301506)], [0, 6, 15]),
      ([(7, 1), (877, 146), (15335263, 851959)], [6, 16]),
      ([(5, 2), (5, 2), (3181, 530), (2372509, 395418)], [4, 13, 4]),
      ([(3877, 646), (24282481, 2023540)], [2, 20])], 0xe0e0e0e0e0e0e0e05ff0dff0c0c0c0c0c07070b030a08030a0a09090807070707070707070707070606060505040403ff030201ff00ffff),
    -- ternary position 24
    ([
      ([(7, 1), (53796102187, 8966017031)], [23, 0]),
      ([(313810596091, 5811307335)], [22, 1]),
      ([(127, 7), (2226905173, 371150862)], [18, 5]),
      ([(5, 2), (112980423937, 4707517664)], [0, 15, 7]),
      ([(31397, 15698), (8995583, 4497791)], [14, 9]),
      ([(19, 3), (37, 6), (757, 126), (530713, 22113)], [12, 11]),
      ([(7, 1), (10853, 5426), (3717599, 1858799)], [11, 12]),
      ([(10079, 5039), (28021589, 14010794)], [10, 13]),
      ([(5, 2), (5, 2), (13, 2), (1738027937, 54313373)], [0, 7, 15]),
      ([(282558683207, 141279341603)], [0, 7, 8, 6]),
      ([(5, 2), (7, 1), (23, 11), (647, 323), (542263, 12911)], [0, 7, 15]),
      ([(282429538669, 47071589778)], [7, 16]),
      ([(29, 14), (9738949559, 4869474779)], [6, 17]),
      ([(5, 2), (71293, 914), (1584613, 88034)], [0, 3, 19]),
      ([(5, 2), (36269, 18134), (1557653, 778826)], [0, 3, 11, 7]),
      ([(139, 23), (967, 161), (2101207, 350201)], [2, 21])], 0xf0f0f0f0f0f0f0f050e0e0e020200000d0c0c0c0c0c0b0b0b0b0a0a0a0a0902020101000807070707070707070707070606060505040403000003ff020202020202010101010000ff),
    -- ternary position 25
    ([
      ([(7, 1), (29, 14), (4057, 169), (2057597, 1028798)], [25]),
      ([(5, 2), (5, 2), (42457, 3538), (1064341, 3942)], [24, 0]),
      ([(792277, 132046), (1307087, 653543)], [0, 22, 1]),
      ([(7, 1), (2767, 461), (50225249, 12556312)], [0, 21, 0, 1]),
      ([(847676029933, 15697704258)], [18, 6]),
      ([(7, 1), (121065828047, 60532914023)], [0, 15, 0, 7]),
      ([(13, 2), (17, 4), (3919, 653), (978287, 489143)], [14, 10]),
      ([(7, 1), (121041381761, 30260345440)], [0, 11, 12]),
      ([(19, 3), (44594140447, 7432356741)], [10, 14]),
      ([(5, 2), (13, 2), (733, 122), (1301, 650), (13669, 34)], [8, 16]),
      ([(17, 4), (5927, 2963), (8410343, 4205171)], [0, 5, 10, 7]),
      ([(23, 11), (36838642927, 6139773821)], [0, 5, 4, 13]),
      ([(7, 1), (134490255479, 67245127739)], [0, 3, 18, 1]),
      ([(847289140967, 423644570483)], [0, 3, 7, 12]),
      ([(31, 5), (10039, 1673), (2823407, 1411703)], [0, 1, 19, 2]),
      ([(5, 2), (101, 50), (1677800279, 119842877)], [0, 1, 9, 12])], 0x8080f0004040e000d0c0c0004040c0c01000b0b0b0a0008080000090909090909090909090909080808080808080808080800000007000606050502000100010100040404040404000303000200010100),
    -- ternary position 26
    ([
      ([(13, 2), (260704187521, 4345069792)], [25, 0]),
      ([(7, 1), (17, 4), (1327, 221), (33981757, 5663626)], [0, 23, 1]),
      ([(13, 2), (260213, 130106), (918397, 153066)], [0, 23, 1]),
      ([(109, 6), (59929, 4994), (403537, 8407)], [23, 2]),
      ([(199, 33), (463, 77), (28269077, 14134538)], [0, 21, 3]),
      ([(2542253248819, 423708874803)], [18, 7]),
      ([(16193, 2024), (156981101, 78490550)], [17, 8]),
      ([(44159, 22079), (63958387, 10659731)], [0, 15, 7, 1]),
      ([(2541870611299, 47071677987)], [14, 11]),
      ([(5881, 245), (432216691, 72036115)], [12, 13]),
      ([(29, 14), (113, 14), (379, 63), (577, 24), (3547, 591)], [11, 14]),
      ([(7, 1), (13, 2), (17, 4), (1997, 998), (822781, 9142)], [10, 15]),
      ([(17, 4), (154927, 25821), (1930219, 321703)], [0, 7, 17]),
      ([(29, 14), (263, 131), (2377, 198), (140207, 6373)], [0, 7, 17]),
      ([(13, 2), (195528140809, 2327715962)], [7, 18]),
      ([(43943, 21971), (57844613, 4131758)], [6, 19]),
      ([(7, 1), (13, 2), (137077, 22846), (203773, 33962)], [4, 21]),
      ([(103, 17), (24678309013, 4113051502)], [2, 23])], 0x111111111111111111111010101010101010101010100f0f0f0f0f0f0e0e0e0e0e0e0d0d0d0d060505040c030c0c0b0b0b0b0b0b0b0b0b0b0b0a0a0a0a0a0a090909080806060303030700ff060606060505050505050404030300ff030303020100ff)]

def rows26 : List ℕ :=
  [1, 2541865828330, 5083731656659, 847288609444, 282429536482, 2824295364811, 564859072963,
   94143178828, 941431788271, 188286357655, 31381059610, 2573246887939, 5115112716268, 878669669053,
   125524238437, 219667417264, 62762119219, 910050728662, 387420490, 94530599317, 188673778144,
   31768480099, 774840979, 94918019806, 129140164, 847417749607, 282558676645, 564988213126, 43046722,
   2541908875051, 5083774703380, 847331656165, 282472583203, 94186225549, 941474834992, 188329404376,
   172186885, 282601723366, 4782970, 9565939, 531442, 847289140885, 1062883, 177148, 847288786591,
   129317311, 847417926754, 354295, 847288963738, 59050, 31381118659, 62762178268, 129199213, 43105771,
   172245934, 590491, 118099, 31381177708, 62762237317, 43164820, 6562, 2541865834891, 282429543043,
   2824295371372, 94143185389, 31381066171, 2573246894500, 62762125780, 387427051, 774847540,
   129146725, 13123, 94143191950, 387433612, 129153286, 2188, 847288611631, 94143181015, 941431790458,
   61237, 120286, 730, 847288610173, 129140893, 177877, 129318040, 355024, 82, 847288609525,
   282429536563, 94143178909, 188286357736, 387420571, 94530599398, 43046803, 847331656246,
   94186225630, 188329404457, 531523, 10, 847288609453, 31381059619, 387420499, 31768480108, 43046731,
   847331656174, 531451, 59059, 118108]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma survive26 {r : ℕ} (h : Miss r) : 2 ^ r % 3 ^ 27 ∈ rows26 := by
  exact lifted (d := 2) h levels26 [1] rows26 (List.mem_singleton.mpr (mod_nine h.six))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Candidates and hints for ternary positions 27 through 34. -/
def levels34 : List Layer :=
  [
    -- ternary position 27
    ([
      ([(5737, 239), (1772261341, 59075378)], [26, 0]),
      ([(23, 11), (113, 14), (3042719131, 101423971)], [24, 2]),
      ([(13, 2), (1180410626831, 590205313415)], [0, 22, 3]),
      ([(5, 2), (31, 5), (5101, 850), (19329007, 3221501)], [0, 21, 4]),
      ([(757, 126), (11234170613, 5617085306)], [0, 21, 2, 1]),
      ([(5, 2), (5, 2), (181, 30), (1712955077, 856477538)], [0, 21, 0, 3]),
      ([(17, 4), (67, 11), (6695333543, 3347666771)], [18, 8]),
      ([(2065759, 344293), (3691489, 307624)], [17, 9]),
      ([(8472929141153, 1059116142644)], [0, 15, 8, 1]),
      ([(383, 191), (20156093239, 3359348873)], [0, 15, 6, 3]),
      ([(1297, 108), (5879415781, 326634210)], [14, 12]),
      ([(47, 23), (397, 22), (977, 244), (418303, 69717)], [12, 14]),
      ([(5, 2), (1399, 233), (1090149773, 545074886)], [11, 15]),
      ([(5, 2), (5, 2), (163, 27), (39317, 19658), (95191, 3173)], [0, 9, 16]),
      ([(67, 11), (79, 13), (5477, 2738), (264127, 44021)], [0, 9, 11, 4]),
      ([(7625597603087, 3812798801543)], [0, 9, 16]),
      ([(503, 251), (2467, 411), (6221077, 1036846)], [0, 7, 14, 3]),
      ([(34033, 2836), (448129609, 18672067)], [8, 18]),
      ([(5, 2), (5, 2), (601, 25), (1951, 325), (260137, 21678)], [7, 19]),
      ([(7625597485717, 1270932914286)], [6, 20]),
      ([(1732519, 288753), (4401451, 244525)], [4, 22]),
      ([(17, 4), (23, 11), (79, 13), (271, 45), (751, 125), (1213, 202)], [2, 24])], 0x151515151515151515151414141414141414141414141313131313131212121212120706101107060603000310010100ff0f0f0f0f0b070d070e0e0d0c0c0c0c0c0c0b0b0b0a0a070709090901080000ff070707070606060606060403050504000003020202010101ff0000ff),
    -- ternary position 28
    ([
      ([(17, 4), (61, 10), (51474621403, 8579103567)], [0, 26, 0]),
      ([(252001, 21000), (151300937, 18912617)], [0, 26, 0]),
      ([(7, 1), (13, 2), (279325915201, 23277159600)], [26, 1]),
      ([(5, 2), (19, 3), (271, 45), (921502469, 460751234)], [25, 2]),
      ([(109, 6), (199, 33), (1067688073, 1218822)], [24, 3]),
      ([(1543, 257), (19829250239, 9914625119)], [0, 22, 3, 0]),
      ([(31, 5), (67, 11), (11104997021, 427115270)], [0, 22, 4]),
      ([(2789, 1394), (10947927931, 1824654655)], [0, 21, 4, 0]),
      ([(3187, 531), (14395704157, 799761342)], [22, 0, 4]),
      ([(7, 1), (1381, 230), (13099, 59), (181157, 90578)], [0, 21, 5]),
      ([(163, 27), (1171, 195), (239708981, 23970898)], [0, 17, 9]),
      ([(23, 11), (19927, 3321), (50120599, 8353433)], [0, 17, 4, 4]),
      ([(2010221, 1005110), (11396041, 949670)], [0, 17, 3, 5]),
      ([(5, 2), (5, 2), (5, 2), (13, 2), (257, 8), (54778621, 9129770)], [17, 10]),
      ([(22876835501683, 1270935305649)], [16, 11]),
      ([(19, 3), (26449, 2204), (91046303, 45523151)], [0, 13, 13]),
      ([(21841, 26), (1047424661, 523712330)], [0, 13, 13]),
      ([(457, 38), (53881, 2245), (929059, 154843)], [12, 15]),
      ([(13, 2), (79, 13), (22275357967, 3712559661)], [11, 16]),
      ([(13, 2), (13, 2), (270916958749, 45152826458)], [10, 11, 5]),
      ([(13, 2), (56731, 9455), (62038507, 10339751)], [10, 17]),
      ([(13, 2), (1762167202513, 73423633438)], [10, 11, 5]),
      ([(159503, 79751), (143622211, 23937035)], [0, 7, 13, 5]),
      ([(22877567302501, 423658653750)], [8, 9, 9]),
      ([(439, 73), (2909, 1454), (23885021, 11942510)], [8, 18, 0]),
      ([(7, 1), (7, 1), (9103, 1517), (51498913, 1072894)], [8, 14, 4]),
      ([(37, 6), (61, 10), (20271858623, 10135929311)], [0, 6, 20]),
      ([(37, 6), (127, 7), (30671, 15335), (158731, 407)], [0, 6, 2, 17]),
      ([(22876792455691, 762559748523)], [6, 21]),
      ([(22876792455043, 3812798742507)], [4, 23]),
      ([(7, 1), (13, 2), (997, 166), (252149773, 42024962)], [2, 25])], 0x1e1e1e1e1e1e1e1e1e1e1d1d1d1d1d1d1d1d1d1d1d1d1c1c1c1c1c1c1b1b031a031a0d0a1918ff0d170a1616161616ff0404020100ff0e151514110e0e0e0d091300ff121212121212111111100f0e0e0e0e0e0e0e0e0e0e0e0e0d0d0d0d0b0a0c0b0b0a090909060803020207ff0606030305ff04040403030302020100ff),
    -- ternary position 29
    ([
      ([(5, 2), (7, 1), (1960867924711, 65362264157)], [0, 28])], 0x0),
    -- ternary position 30
    ([
      ([(411782264189299, 22876792454961)], [30]),
      ([(211, 35), (1613, 26), (739385611, 123230935)], [0, 27, 1]),
      ([(4231, 705), (55871784929, 13967946232)], [0, 26, 0, 1]),
      ([(5, 2), (5, 2), (5, 2), (3541, 118), (499615537, 20817314)], [0, 26, 2]),
      ([(208432997922979, 34738832987163)], [26, 3]),
      ([(17, 4), (12161083570829, 6080541785414)], [25, 4]),
      ([(19, 3), (37, 6), (757, 126), (387419761, 1076166)], [24, 5]),
      ([(7, 1), (157, 26), (3529, 147), (53111287, 2950627)], [23, 6]),
      ([(3121, 26), (73309614101, 7330961410)], [0, 21, 5, 1]),
      ([(5, 2), (113, 14), (378016799467, 63002799911)], [22, 4, 2]),
      ([(151, 5), (21019, 3503), (64870831, 10811805)], [18, 11]),
      ([(691399, 115233), (297789229, 49631538)], [16, 13]),
      ([(2069, 1034), (68539, 11423), (1451909, 725954)], [14, 15]),
      ([(149, 74), (39727, 6621), (34782907, 5797151)], [0, 10, 5, 12]),
      ([(5, 2), (3791197, 210622), (10861537, 452564)], [0, 10, 18]),
      ([(205891132153699, 34315188692283)], [10, 19]),
      ([(463, 77), (1129, 94), (13759, 2293), (28627, 367)], [8, 21]),
      ([(109, 6), (75403, 4189), (25050853, 1391714)], [4, 25]),
      ([(53, 26), (3885330436873, 323777536406)], [0, 1, 19, 7]),
      ([(13, 2), (17, 4), (931634084281, 7763617369)], [0, 1, 9, 17])], 0xf0f130b0b0a0a1205001111111111111111111111110e0d000005000f0f07070705000010101010101010101010101010101010101010101010101010101010100f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e0e0d0d05000005000c0c0c0b0b0b0b0b0b0b0b0b0b0b0b060605000a0a0a0a0a0a0a0a0509000707070504040008080007070707070707070606060505050404030200010000),
    -- ternary position 31
    ([
      ([(29, 14), (29, 14), (734451125189, 367225562594)], [0, 30])], 0x0),
    -- ternary position 32
    ([
      ([(7, 1), (13, 2), (73, 3), (1301, 650), (5209, 217), (41669, 20834)], [28, 3]),
      ([(13, 2), (232823, 116411), (682769221, 113794870)], [0, 26, 2, 1]),
      ([(13, 2), (17, 4), (724837, 120806), (11662921, 485955)], [0, 26, 4]),
      ([(151, 5), (21493, 3582), (1143487687, 190581281)], [26, 5]),
      ([(8839, 1473), (419378624993, 104844656248)], [0, 24, 6]),
      ([(1861493074946273, 465373268736568)], [0, 24, 1, 4]),
      ([(103, 17), (1381, 230), (13029130561, 54288044)], [24, 7]),
      ([(31, 5), (263, 131), (1367, 683), (332533361, 41566670)], [0, 22, 8]),
      ([(1860739929515657, 12572567091322)], [0, 22, 3, 4]),
      ([(7, 1), (13, 2), (17, 4), (2137, 178), (13417, 559), (41777, 5222)], [22, 9]),
      ([(1583, 791), (91801, 1530), (12751873, 132832)], [0, 17, 4, 8]),
      ([(5, 2), (200029, 33338), (1852751669, 926375834)], [17, 14]),
      ([(7, 1), (13, 2), (73, 3), (97, 8), (577, 24), (769, 64), (6481, 135)], [16, 15]),
      ([(44623, 2479), (41526123157, 2307006842)], [14, 17]),
      ([(13, 2), (103, 17), (374681, 93670), (4103887, 683981)], [0, 11, 17, 1]),
      ([(19, 3), (151, 5), (269, 134), (5437, 302), (441811, 73635)], [0, 11, 12, 6]),
      ([(5, 2), (5, 2), (13, 2), (5701600584353, 356350036522)], [0, 11, 19]),
      ([(1853020189028989, 308836698171498)], [11, 20]),
      ([(3706040377762733, 1853020188881366)], [0, 9, 21]),
      ([(7, 1), (7, 1), (7, 1), (641, 32), (8462750833, 176307309)], [0, 9, 16, 4]),
      ([(1117819, 62101), (1657710407, 828855203)], [0, 9, 1, 19]),
      ([(1860645786343391, 930322893171695)], [0, 7, 18, 4]),
      ([(47, 23), (4999, 119), (7897588261, 69277090)], [0, 7, 17, 5]),
      ([(682519, 113753), (2715110249, 678777562)], [0, 7, 14, 8]),
      ([(7, 1), (1290439, 215073), (205137341, 102568670)], [0, 7, 9, 13]),
      ([(5, 2), (2381, 238), (155650582853, 77825291426)], [0, 7, 23]),
      ([(13, 2), (233, 29), (631, 15), (969508271, 96950827)], [7, 24]),
      ([(17, 4), (1615981, 269330), (67452023, 33726011)], [6, 25]),
      ([(7, 1), (13, 2), (73, 3), (1493, 746), (186834077, 93417038)], [4, 27]),
      ([(47, 23), (549167, 274583), (71792299, 3988461)], [2, 29])], 0x1d1d1d1d1d1d1d1d1d1d1d1c1c1c1c1c1c1c1c1c1c1c1c1b1b1b1b1b1b1b1b1b1a1a1a1a1a1a1a1a1a1a19191919191919190b18181809090909091717170606161515150000ff0c09090012140c0c0c0b09090913130000121111111111111110100f0eff0d0d0d0c0c0c0c0c0c0c0c0c0c0c0c0b0b0b0b0b0a00ff090a0a00ff09090909090909090909090909090909080708070800000706060605050403ff020001ff000000ffff),
    -- ternary position 33
    ([
      ([(5, 2), (53, 26), (113, 14), (257, 8), (313, 26), (593, 74), (5189, 2594)], [32, 0]),
      ([(11324012265205697, 2831003066301424)], [0, 29, 2]),
      ([(5, 2), (271, 45), (257731, 8591), (16573327, 2762221)], [0, 27, 1, 2]),
      ([(7, 1), (19, 3), (1123, 187), (74745242791, 12457540465)], [28, 4]),
      ([(5, 2), (307, 17), (21517, 3586), (336851953, 28070996)], [0, 26, 5]),
      ([(604433, 151108), (9550400617, 265288906)], [0, 26, 2, 2]),
      ([(5589562956495473, 1397390739123868)], [0, 26, 0, 4]),
      ([(1021, 170), (5459658924119, 2729829462059)], [0, 26, 5]),
      ([(19, 3), (97, 8), (555661, 92610), (5430811, 905135)], [26, 6]),
      ([(31, 5), (358676400700661, 179338200350330)], [0, 24, 7]),
      ([(5, 2), (1113506690529991, 185584448421665)], [0, 24, 1, 5]),
      ([(5, 2), (167, 83), (2143, 17), (2903, 1451), (1070207, 535103)], [24, 8]),
      ([(5, 2), (5, 2), (5, 2), (13, 2), (173, 86), (39549009431, 19774504715)], [0, 22, 9]),
      ([(881351, 440675), (6333494263, 1055582377)], [0, 22, 4, 4]),
      ([(13, 2), (71, 35), (1429, 14), (4073, 1018), (1036229, 518114)], [0, 22, 3, 5]),
      ([(5, 2), (151, 5), (779599, 129933), (9446191, 1574365)], [0, 22, 1, 7]),
      ([(577, 24), (9634474779229, 535248598846)], [22, 10]),
      ([(17, 4), (293, 146), (117101, 58550), (19061377, 198556)], [0, 17, 14]),
      ([(5, 2), (5, 2), (15647, 7823), (14269668937, 1189139078)], [0, 17, 9, 4]),
      ([(7, 1), (13, 2), (9319, 1553), (6555383701, 218512790)], [18, 4, 9]),
      ([(37, 6), (397, 22), (378450588583, 63075098097)], [17, 15]),
      ([(5, 2), (1277, 638), (35753, 8938), (24351629, 12175814)], [16, 16]),
      ([(5559060571338493, 926510095223082)], [14, 18]),
      ([(5, 2), (757, 126), (161873, 20234), (9073213, 1512202)], [12, 20]),
      ([(5559060566732671, 926510094455445)], [11, 21]),
      ([(5, 2), (17, 4), (1021, 170), (64319149151, 32159574575)], [0, 9, 17, 4]),
      ([(41, 10), (135772833270721, 5657201386280)], [0, 9, 16, 5]),
      ([(127, 7), (43772130446249, 10943032611562)], [0, 9, 22]),
      ([(13, 2), (4919, 2459), (173864624347, 4139633913)], [0, 7, 24]),
      ([(7, 1), (797419622716721, 199354905679180)], [0, 7, 19, 4]),
      ([(13, 2), (19, 3), (409, 34), (55103156351, 5510315635)], [0, 7, 18, 5]),
      ([(5559154709740913, 694894338717614)], [0, 7, 14, 9]),
      ([(13, 2), (2473, 103), (74453, 37226), (2322479, 1161239)], [8, 9, 14]),
      ([(37, 6), (7853, 3926), (19132163527, 3188693921)], [0, 7, 24]),
      ([(191911, 31985), (28966867801, 1206952825)], [7, 25]),
      ([(5559060566556253, 132358584918006)], [6, 26]),
      ([(5, 2), (17, 4), (1231, 205), (53128117423, 8854686237)], [4, 28]),
      ([(13, 2), (17, 4), (2273, 284), (22132969829, 11066484914)], [0, 1, 30]),
      ([(13, 2), (13159, 2193), (33699963749, 16849981874)], [0, 1, 27, 2]),
      ([(5559907855164977, 694988481895622)], [0, 1, 22, 7]),
      ([(13, 2), (167, 83), (4001, 500), (639989813, 319994906)], [0, 1, 15, 14]),
      ([(7, 1), (1429, 14), (555739334861, 277869667430)], [0, 1, 7, 22])], 0x292917151528281027262524242424242424242424242423232323232323232322222222222222222222212121212121212114201d1c10101010101f1f1f0b0b081e1e1e1d1d00001c1b1b1b1b1b1b17151515141010101a1a191900ff18181818181818171717171717171616161515151515151515151515151414141414131200001110111112000011101010101010101010101010101010100e000c0f0f0f0e0d0d000c0b0b0b0a0a000908080808080706050000040302ff0000010000ff),
    -- ternary position 34
    ([
      ([(19, 3), (7300529, 1825132), (120230521, 5009605)], [0, 33])], 0x0)]

def rows34 : List ℕ :=
  [1, 5559060566555524, 11118121133111047, 1853020188851842, 3706040377703683, 205891132094650,
   5764951698650173, 2058911320946491, 3911931509798332, 22876792454962, 5581937359010485,
   11140997925566008, 228767924549611, 45753584909923, 5604814151465446, 7625597484988,
   5566686164040511, 1860645786336829, 3713665975188670, 213516729579637, 30502389939949,
   15251194969975, 2541865828330, 1855562054680171, 3708582243532012, 5083731656659, 1858103920508500,
   847288609444, 5559907855164967, 1853867477461285, 8472886094431, 16098483579418, 282429536482,
   2824295364811, 564859072963, 94143178828, 5559154709734351, 1853114332030669, 22970935633789,
   45847728088750, 7719740663815, 941431788271, 1853961620640112, 8567029273258, 188286357655,
   5559248852913178, 1853208475209496, 7813883842642, 31381059610, 205922513154259, 22908173514571,
   45784965969532, 7656978544597, 213548110639246, 2573246887939, 5115112716268, 878669669053,
   125524238437, 23002316693398, 219667417264, 62762119219, 205953894213868, 7688359604206,
   910050728662, 387420490, 5559060953976013, 1853020576272331, 3706040765124172, 22877179875451,
   94530599317, 5559155097154840, 188673778144, 5559249240333667, 31768480099, 774840979,
   5559061341396502, 1853020963692820, 3706041152544661, 22877567295940, 94918019806, 129140164,
   205891261234813, 847417749607, 282558676645, 564988213126, 43046722, 7625640531709, 15251238016696,
   2541908875051, 5083774703380, 847331656165, 282472583203, 94186225549, 941474834992, 188329404376,
   172186885, 282601723366, 4782970, 22876797237931, 9565939, 531442, 1853020189383283,
   3706040378235124, 205891132626091, 847289140885, 1062883, 205891133157532, 177148, 205891132271797,
   847288786591, 129317311, 847417926754, 354295, 847288963738, 59050, 5559060566614573,
   11118121133170096, 1853020188910891, 22876792514011, 45753584968972, 7625597544037, 30502389998998,
   31381118659, 22908173573620, 62762178268, 129199213, 43105771, 7625640590758, 172245934, 590491,
   118099, 1853020188969940, 22876792573060, 31381177708, 62762237317, 43164820, 6562,
   5559060566562085, 1853020188858403, 3706040377710244, 22876792461523, 45753584916484, 7625597491549,
   30502389946510, 15251194976536, 2541865834891, 282429543043, 2824295371372, 94143185389,
   22970935640350, 45847728095311, 31381066171, 7656978551158, 2573246894500, 62762125780,
   7688359610767, 387427051, 5559060953982574, 22877179882012, 774847540, 129146725, 13123,
   22876792468084, 45753584923045, 7625597498110, 94143191950, 387433612, 22877179888573, 129153286,
   2188, 205891132096837, 22876792457149, 228767924551798, 847288611631, 94143181015, 22970935635976,
   941431790458, 61237, 120286, 730, 205891132095379, 847288610173, 129140893, 205891261235542, 177877,
   205891132272526, 129318040, 355024, 82, 847288609525, 282429536563, 94143178909, 188286357736,
   387420571, 94530599398, 43046803, 847331656246, 94186225630, 188329404457, 531523, 10,
   5559060566555533, 205891132094659, 847288609453, 31381059619, 387420499, 31768480108, 43046731,
   847331656174, 531451, 59059, 118108]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma survive34 {r : ℕ} (h : Miss r) : 2 ^ r % 3 ^ 35 ∈ rows34 := by
  exact lifted (d := 27) h levels34 rows26 rows34 (survive26 h)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Candidates and hints for ternary positions 35 through 39. -/
def levels39 : List Layer :=
  [
    -- ternary position 35
    ([
      ([(5, 2), (79, 13), (173, 86), (1464302190649, 122025182554)], [35]),
      ([(5, 2), (13, 2), (5184623, 2592311), (181452749, 90726374)], [0, 32, 1]),
      ([(79, 13), (108191, 54095), (6287238319, 1047873053)], [0, 31, 2]),
      ([(1009, 84), (51625824003911, 25812912001955)], [0, 29, 1, 2]),
      ([(13, 2), (368089, 30674), (10460351017, 435847959)], [28, 6]),
      ([(13327, 2221), (3893763854231, 1946881927115)], [0, 26, 4, 2]),
      ([(5, 2), (7, 1), (13, 2), (241, 4), (42239, 21119), (10848041, 542402)], [0, 26, 2, 4]),
      ([(13, 2), (3739301, 1869650), (1029538291, 171589715)], [0, 26, 7]),
      ([(50034086964828037, 2779671498046002)], [26, 8]),
      ([(5, 2), (5, 2), (7757, 3878), (286664705191, 3185163391)], [0, 24, 7, 1]),
      ([(23, 11), (2255887503324391, 375981250554065)], [0, 24, 6, 2]),
      ([(7, 1), (7147403932648027, 1191233988774671)], [24, 10]),
      ([(5, 2), (3389, 242), (2952590099863, 492098349977)], [23, 11]),
      ([(5, 2), (17, 4), (19, 3), (3980087, 180913), (7784761, 648730)], [0, 21, 4, 7]),
      ([(7, 1), (98377, 8198), (72654066599, 36327033299)], [0, 21, 2, 9]),
      ([(29, 14), (89, 11), (599, 299), (10267, 1711), (3151999, 525333)], [0, 21, 12]),
      ([(167, 83), (3960581, 1980290), (78444557, 39222278)], [0, 17, 13, 2]),
      ([(7, 1), (13, 2), (31, 5), (197, 98), (100030421657, 25007605414)], [18, 14, 1]),
      ([(5, 2), (10006478503349863, 1667746417224977)], [0, 16, 7, 9]),
      ([(13, 2), (23, 11), (167329582414871, 83664791207435)], [16, 18]),
      ([(50031545103782677, 8338590850630446)], [14, 20]),
      ([(13, 2), (163, 27), (4289, 536), (5527649089, 153545808)], [0, 11, 17, 4]),
      ([(50032392388140593, 12508098097035148)], [0, 11, 12, 9]),
      ([(5, 2), (389, 194), (561367, 7197), (46010927, 23005463)], [0, 10, 18, 4]),
      ([(19, 3), (19, 3), (67, 11), (26813, 13406), (77146549, 12857758)], [0, 10, 5, 17]),
      ([(13, 2), (4561, 380), (843801883849, 11719470609)], [10, 24]),
      ([(269, 134), (1447, 241), (128535503783, 64267751891)], [8, 26]),
      ([(5, 2), (10047487246219309, 1674581207703218)], [0, 6, 22, 4]),
      ([(19, 3), (409, 34), (6438346723409, 1609586680852)], [0, 6, 17, 9]),
      ([(7, 1), (7147363585571491, 1191227264261915)], [6, 28]),
      ([(7, 1), (199, 33), (35917008174881, 8979252043720)], [0, 3, 20, 9]),
      ([(41, 10), (487, 81), (761, 190), (32983, 5497), (110921, 5546)], [0, 1, 30, 1]),
      ([(50237436231094367, 25118718115547183)], [0, 1, 27, 4]),
      ([(41, 10), (577, 24), (839, 419), (2520749207, 1260374603)], [0, 1, 22, 9]),
      ([(163, 27), (293, 146), (37489, 781), (27943777, 194054)], [0, 1, 19, 12]),
      ([(29, 14), (37, 6), (46627721795359, 706480633263)], [0, 1, 15, 16]),
      ([(23, 11), (2175284569544833, 181273714128736)], [0, 1, 9, 22])], 0x191924131323232221201f0000131313130c000c0c0b1e001d1d1d1d1d1d1d1d1d19190c0c0c1c04041b001a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1919191919191919191919191919191919191919191900001818001700150016150200001414141313131313131313131313130b0b1200000c0410101100000c0c0c0c04101000000f0f0f0f0c0c0c0e08080d0d040400000c0c0c0c0c0c0c0c0c0c0c0c0c0b0b0b07000a0900080808080807040605050000040404040404030300000200010000),
    -- ternary position 36
    ([
      ([(7, 1), (2677, 446), (1328911, 44297), (8036401, 133940)], [35, 0]),
      ([(5, 2), (17, 4), (269, 134), (6807509112773, 200220856258)], [33, 2]),
      ([(151947655485850963, 25324609247641827)], [32, 3]),
      ([(150300526429093771, 5010017547636459)], [30, 5]),
      ([(8713, 121), (17229141752491, 574304725083)], [28, 7]),
      ([(218372993, 54593248), (687366413, 343683206)], [27, 8]),
      ([(7, 1), (313, 26), (137012484858811, 4567082828627)], [26, 9]),
      ([(13, 2), (11545958430181841, 2886489607545460)], [0, 23, 1, 9]),
      ([(5, 2), (36293, 18146), (827130301469, 413565150734)], [0, 23, 11]),
      ([(13, 2), (19, 3), (1215341557640393, 43405055630014)], [0, 22, 12]),
      ([(16556311, 2759385), (9065716607, 4532858303)], [0, 22, 12]),
      ([(31, 5), (9511, 317), (509069860291, 84844976715)], [22, 13]),
      ([(109, 6), (433, 12), (8209, 342), (19441, 810), (19927, 3321)], [18, 17]),
      ([(5, 2), (7, 1), (17, 4), (252259891472503, 42043315245417)], [17, 18]),
      ([(19, 3), (9281, 580), (851170956737, 212792739184)], [16, 19]),
      ([(197, 98), (761901702039503, 380950851019751)], [14, 21]),
      ([(1229329, 102444), (122094764947, 2907018213)], [12, 23]),
      ([(37321, 311), (4021743323753, 91403257358)], [0, 10, 13, 10]),
      ([(5953, 496), (4753849, 198077), (10607521, 883960)], [11, 24]),
      ([(7823, 3911), (1912681, 159390), (10031117, 5015558)], [10, 25]),
      ([(565319, 282659), (265504317557, 132752158778)], [8, 27]),
      ([(150094635297001309, 25015772549500218)], [7, 28]),
      ([(163, 27), (2741, 1370), (4357, 726), (77104721, 19276180)], [6, 29]),
      ([(239, 119), (916501, 11750), (685226777, 171306694)], [4, 31]),
      ([(150094635296999131, 25015772549499855)], [2, 33])], 0x18181818181818181818181818171717171717171717171717171717161616161616161616151515151515151515151514141414141414141414141414141414141414141414141414141414141414141413131313131313131313131313131313131313131313111100120d0d11110300ff101010101010101010100f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0d0d0d0d0d0d0d0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a0a0a0a0502090504040201090807ff050505020100ff02060202ff05050505050505050504040404040403030303030302020201010100ff),
    -- ternary position 37
    ([
      ([(5, 2), (29, 14), (26717297, 6679324), (154976069, 77488034)], [36, 0]),
      ([(5, 2), (31, 5), (34895239, 5815873), (175751743, 29291957)], [0, 34, 1]),
      ([(7, 1), (47, 23), (89, 11), (121607, 60803), (254474653, 42412442)], [0, 32, 3]),
      ([(4597, 766), (5492161, 57210), (18275183, 9137591)], [0, 32, 3]),
      ([(902420831970846569, 225605207992711642)], [0, 31, 4]),
      ([(37, 6), (211, 35), (2957, 1478), (44041, 3670), (446533, 74422)], [0, 31, 4]),
      ([(376081, 15670), (1212634665377, 151579333172)], [0, 29, 2, 3]),
      ([(5, 2), (5, 2), (18012271307338093, 3002045217889682)], [28, 8]),
      ([(5, 2), (7, 1), (151, 5), (170402164120999, 28400360686833)], [0, 26, 9]),
      ([(5, 2), (5, 2), (5, 2), (17, 4), (214517925672959, 107258962836479)], [0, 26, 5, 3]),
      ([(452144551677334193, 56518068959666774)], [0, 26, 4, 4]),
      ([(23558441, 1177922), (19122548161, 1593545680)], [0, 26, 2, 6]),
      ([(13, 2), (137, 34), (3097121, 774280), (81633193, 3401383)], [26, 10]),
      ([(29, 14), (31054091692089799, 5175681948681633)], [0, 24, 11]),
      ([(7, 1), (19, 3), (3427397095835807, 1713698547917903)], [0, 24, 7, 3]),
      ([(452137773368458649, 56517221671057331)], [0, 24, 6, 4]),
      ([(5, 2), (7, 1), (7, 1), (199, 33), (11213, 5606), (22153, 1846), (37181, 18590)], [0, 24, 1, 9]),
      ([(5, 2), (229, 38), (759557, 379778), (517750873, 43145906)], [24, 12]),
      ([(13, 2), (17, 4), (19, 3), (10433, 652), (10278540073, 428272503)], [23, 13]),
      ([(73, 3), (12336545796754169, 3084136449188542)], [0, 21, 14]),
      ([(7, 1), (37, 6), (367, 61), (5263542259277, 2631771129638)], [0, 21, 12, 1]),
      ([(53881, 2245), (8360829019583, 4180414509791)], [0, 21, 7, 6]),
      ([(1061, 530), (424402981026901, 70733830171150)], [0, 21, 4, 9]),
      ([(5, 2), (5, 2), (13, 2), (101, 50), (198193, 16516), (69214049, 17303512)], [22, 2, 11]),
      ([(450283906278417853, 75047317713069642)], [18, 18]),
      ([(13, 2), (89, 11), (5279, 377), (60169, 5014), (1225261, 204210)], [17, 19]),
      ([(541, 90), (1664635511691389, 832317755845694)], [0, 15, 20]),
      ([(1409, 352), (109717, 18286), (5825477149, 970912858)], [0, 13, 22]),
      ([(37, 6), (37, 6), (10601, 2650), (31026739687, 5171123281)], [0, 13, 22]),
      ([(5, 2), (90056781178305761, 22514195294576440)], [12, 24]),
      ([(13, 2), (31, 5), (127849, 10654), (8739448813, 1456574802)], [11, 25]),
      ([(47, 23), (73, 3), (113, 14), (2322829103159, 1161414551579)], [0, 9, 26]),
      ([(23, 11), (137, 34), (193, 16), (740424435161, 37021221758)], [0, 9, 11, 14]),
      ([(5, 2), (19, 3), (1297, 108), (1327, 221), (2087, 1043), (1319561, 65978)], [0, 9, 5, 20]),
      ([(296155799, 148077899), (1520429137, 63351214)], [0, 9, 26]),
      ([(3809593, 35274), (236394757073, 29549344634)], [0, 7, 28]),
      ([(452136926079855767, 226068463039927883)], [0, 7, 23, 4]),
      ([(7, 1), (17, 4), (197, 98), (19207605933157, 3201267655526)], [7, 29]),
      ([(21817, 1818), (20639130306229, 3439855051038)], [6, 30]),
      ([(5, 2), (59473, 2478), (1514246484593, 189280810574)], [4, 32]),
      ([(13, 2), (15667, 2611), (694829, 347414), (3181847, 1590923)], [2, 34])], 0x2828282828282828282828282827272727272727272727272727272726262626262626262625252525252525252525251918181223070723191818181816230c162312121211110c2307230707242423232222222222221d21212119202020071f07071f031f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1d1d1d1d1d1d1c071b1919121212111a0c0c1a1a1a19191919191919181818181818181818181818181818181818181817161513121212130c0c161607071515141312121212121212121212121212121211111111111010100f0e0d00000d0c0c0c0c0c0c0c0c08070b0a0a090908080707070707070504060601ff050404030202010000ff),
    -- ternary position 38
    ([
      ([(17, 4), (40771, 1359), (102793, 4283), (18960241, 395005)], [0, 37])], 0x0),
    -- ternary position 39
    ([
      ([(5, 2), (653, 326), (5209, 217), (476564169391, 79427361565)], [39]),
      ([(17, 4), (47, 23), (383, 191), (1249, 26), (34591, 5765), (340577, 1468)], [37, 1]),
      ([(3761, 94), (1117428819015149, 558714409507574)], [36, 2]),
      ([(5, 2), (109, 6), (5012303, 2506151), (1487595869, 743797934)], [0, 32, 5]),
      ([(82624039, 13770673), (49676096303, 24838048151)], [0, 31, 2, 3]),
      ([(23, 11), (31, 5), (521, 130), (3001, 250), (18979, 3163), (191551, 31925)], [30, 8]),
      ([(4052578029811431229, 675429671635238538)], [28, 10]),
      ([(13, 2), (311878138369639469, 155939069184819734)], [0, 26, 4, 6]),
      ([(13901, 6950), (291530854198543, 48588475699757)], [0, 26, 11]),
      ([(29, 14), (10903, 1817), (170047, 28341), (75373073, 18843268)], [26, 12]),
      ([(4052556000307585711, 225142000017088095)], [25, 13]),
      ([(757, 126), (5353441790552857, 223060074606369)], [24, 14]),
      ([(48589, 8098), (83442924681533, 3209343256982)], [0, 22, 8, 6]),
      ([(13, 2), (61, 10), (5639, 2819), (906263480029, 151043913338)], [0, 22, 3, 11]),
      ([(593, 74), (863, 431), (7918874283403, 146645820063)], [22, 16]),
      ([(53, 26), (13681, 1140), (5589014310449, 1397253577612)], [18, 20]),
      ([(4052555153148116431, 675425858858019405)], [17, 21]),
      ([(176419, 29403), (337973, 168986), (67967671, 11327945)], [0, 15, 10, 11]),
      ([(739, 41), (9844517, 4922258), (557044759, 92840793)], [0, 15, 6, 15]),
      ([(47, 23), (199, 33), (33503, 2393), (44647, 7441), (289669, 48278)], [14, 24]),
      ([(13, 2), (61, 10), (6869, 3434), (744321844603, 124053640767)], [0, 11, 19, 6]),
      ([(61, 10), (557, 278), (3362113, 280176), (35475751, 1970875)], [0, 11, 26]),
      ([(67, 11), (61232637285345569, 7654079660668196)], [0, 10, 23, 3]),
      ([(331, 5), (397, 22), (30839720509709, 15419860254854)], [0, 10, 27]),
      ([(3673, 153), (1103336551325629, 183889425220938)], [10, 28]),
      ([(23, 11), (218453527, 1916259), (806569949, 403284974)], [8, 30]),
      ([(23, 11), (61, 10), (46103, 23051), (62653031087, 31326515543)], [0, 6, 15, 15]),
      ([(757, 126), (5353441417462321, 89224023624372)], [6, 32]),
      ([(4052555153018976349, 225141952945498686)], [4, 34]),
      ([(13, 2), (101, 50), (3023, 1511), (1022401298999, 511200649499)], [0, 1, 30, 5]),
      ([(7, 1), (157, 26), (3687493314888101, 368749331488810)], [0, 1, 13, 22])], 0x1818001e1e0f0f0e0a051d00001c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1b1b1b1b1b1b1b1b1b18181a1a1a0a060605000019191919191919191919191919191919191919191919191919191919191919191919191919191919191818181818181818181818181818181818181818181818181818171717171710100a0a05160202001515150a0514141400001313131310101212120b0a0a0909111111110100101010101010100f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0d0c00000a0a0a0a0d06060c0002000b0b0b0b0b0a0a0a0a0a0a0a0a0a0a0a0909090909090909080806050707000001000100060606060606050505050505050505050004040100030100010001000202010100)]

def rows39 : List ℕ :=
  [1, 4052555153018976268, 450283905890997364, 900567811781994727, 150094635296999122,
   300189270593998243, 50031545098999708, 4102586698117975975, 500315450989997071, 5559060566555524,
   4058114213585531791, 455842966457552887, 55590605665555231, 4108145758684531498, 505874511556552594,
   11118121133111047, 1853020188851842, 4054408173207828109, 452136926079849205, 51884565287851549,
   502168471178848912, 3706040377703683, 4056261193396679950, 205891132094650, 450489797023092013,
   900773702914089376, 50237436231094357, 500521342122091720, 5764951698650173, 55796496797649880,
   2058911320946491, 452342817211943854, 3911931509798332, 22876792454962, 5581937359010485,
   11140997925566008, 228767924549611, 45753584909923, 5604814151465446, 7625597484988,
   4052562778616461255, 450291531488482351, 50039170696484695, 4102594323715460962, 500323076587482058,
   5566686164040511, 4058121839183016778, 55598231263040218, 4108153384282016485, 1860645786336829,
   3713665975188670, 213516729579637, 30502389939949, 15251194969975, 450299157085967338,
   2541865828330, 150097177162827451, 300191812459826572, 1855562054680171, 3708582243532012,
   5083731656659, 150099719028655780, 1858103920508500, 847288609444, 450284753179606807,
   150095482585608565, 300190117882607686, 50032392387609151, 500316298278606514, 5559907855164967,
   1853867477461285, 8472886094431, 50040017985094138, 16098483579418, 282429536482,
   150094917726535603, 300189553023534724, 2824295364811, 564859072963, 94143178828,
   4052555247162155095, 150094729440177949, 5559154709734351, 4058114307728710618, 1853114332030669,
   22970935633789, 45847728088750, 7719740663815, 941431788271, 150095576728787392, 1853961620640112,
   8567029273258, 188286357655, 4052555341305333922, 5559248852913178, 4058114401871889445,
   1853208475209496, 7813883842642, 31381059610, 450283937272056973, 50031576480059317,
   205922513154259, 50237467612153966, 22908173514571, 45784965969532, 7656978544597, 213548110639246,
   2573246887939, 5115112716268, 878669669053, 450284784560666416, 125524238437, 23002316693398,
   219667417264, 62762119219, 450283968653116582, 205953894213868, 7688359604206, 910050728662,
   387420490, 50031545486420197, 5559060953976013, 55590606052975720, 1853020576272331,
   3706040765124172, 22877179875451, 94530599317, 5559155097154840, 188673778144, 5559249240333667,
   31768480099, 50031576867479806, 774840979, 50031545873840686, 5559061341396502, 1853020963692820,
   3706041152544661, 22877567295940, 94918019806, 129140164, 50031545228139871, 205891261234813,
   50237436360234520, 847417749607, 282558676645, 564988213126, 43046722, 4052555153062022989,
   450283905934044085, 7625640531709, 450291531531529072, 15251238016696, 450299157129014059,
   2541908875051, 5083774703380, 847331656165, 450284753222653528, 282472583203, 94186225549,
   941474834992, 188329404376, 172186885, 282601723366, 4782970, 450283905895780333, 22876797237931,
   9565939, 531442, 4052555153019507709, 50031545099531149, 4102586698118507416, 1853020189383283,
   51884565288382990, 3706040378235124, 205891132626091, 847289140885, 1062883, 50031545100062590,
   205891133157532, 177148, 4052555153019153415, 150094635297176269, 300189270594175390,
   50031545099176855, 205891132271797, 847288786591, 50032392387786298, 129317311, 847417926754,
   354295, 150094635297353416, 50031545099354002, 847288963738, 50032392387963445, 59050,
   450283905891056413, 5559060566614573, 455842966457611936, 11118121133170096, 1853020188910891,
   452136926079908254, 22876792514011, 45753584968972, 7625597544037, 450291531488541400,
   30502389998998, 31381118659, 22908173573620, 62762178268, 129199213, 43105771, 7625640590758,
   172245934, 590491, 118099, 1853020188969940, 22876792573060, 31381177708, 62762237317, 43164820,
   6562, 450283905891003925, 5559060566562085, 455842966457559448, 1853020188858403, 3706040377710244,
   22876792461523, 45753584916484, 7625597491549, 450291531488488912, 30502389946510, 15251194976536,
   450299157085973899, 2541865834891, 282429543043, 2824295371372, 94143185389, 22970935640350,
   45847728095311, 31381066171, 450283937272063534, 7656978551158, 2573246894500, 62762125780,
   450283968653123143, 7688359610767, 387427051, 5559060953982574, 22877179882012, 774847540,
   129146725, 13123, 450283905891010486, 22876792468084, 45753584923045, 7625597498110,
   450291531488495473, 94143191950, 387433612, 22877179888573, 129153286, 2188, 4052555153018978455,
   50031545099001895, 4102586698117978162, 205891132096837, 22876792457149, 228767924551798,
   847288611631, 94143181015, 22970935635976, 941431790458, 61237, 120286, 730, 205891132095379,
   847288610173, 129140893, 205891261235542, 177877, 205891132272526, 129318040, 355024, 82,
   50031545098999789, 847288609525, 282429536563, 94143178909, 188286357736, 387420571,
   50031545486420278, 94530599398, 43046803, 847331656246, 94186225630, 188329404457, 531523,
   50031545099531230, 10, 4052555153018976277, 50031545098999717, 4102586698117975984,
   5559060566555533, 205891132094659, 847288609453, 31381059619, 387420499, 31768480108, 43046731,
   847331656174, 531451, 4052555153019507718, 59059, 118108]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma survive39 {r : ℕ} (h : Miss r) : 2 ^ r % 3 ^ 40 ∈ rows39 := by
  exact lifted (d := 35) h levels39 rows34 rows39 (survive34 h)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Candidates and hints for ternary positions 40 through 42. -/
def levels42 : List Layer :=
  [
    -- ternary position 40
    ([
      ([(1170408739, 195068123), (10387538177, 649221136)], [0, 39])], 0x0),
    -- ternary position 41
    ([
      ([(5, 2), (7, 1), (751, 125), (1387597351233433, 115633112602786)], [0, 40])], 0x0),
    -- ternary position 42
    ([
      ([(757, 126), (149896359688944961, 4163787769137360)], [39, 2]),
      ([(109869273037403356573, 6103848502077964254)], [37, 4]),
      ([(23, 11), (3511, 585), (8761939, 1460323), (154856393, 38714098)], [36, 5]),
      ([(72108977, 9013622), (1517488567229, 758744283614)], [33, 8]),
      ([(109420842151701211051, 18236807025283535175)], [32, 9]),
      ([(5, 2), (5, 2), (13, 2), (1096559, 548279), (614196046133, 307098023066)], [30, 4, 6]),
      ([(218838001139817173381, 21883800113981717338)], [0, 27, 13]),
      ([(109419034885097269133, 54709517442548634566)], [0, 27, 13]),
      ([(52644593, 13161148), (2078447007029, 1039223503514)], [27, 14]),
      ([(13, 2), (788063047, 131343841), (21360842759, 10680421379)], [0, 25, 15]),
      ([(218888010655412327569, 2026740839401965996)], [25, 9, 6]),
      ([(14929, 622), (14843593, 206161), (493768003, 82294667)], [24, 17]),
      ([(7, 1), (307, 17), (11777, 1472), (269663, 134831), (16032463, 2672077)], [23, 18]),
      ([(609671941, 101611990), (179471912359, 29911985393)], [22, 19]),
      ([(31799, 1223), (49433, 12358), (90401, 22600), (769997, 384998)], [18, 23]),
      ([(7, 1), (31, 5), (77193173, 38596586), (6532118753, 816514844)], [17, 24]),
      ([(109418989131555405931, 1215766545906171177)], [16, 25]),
      ([(23, 11), (11519, 5759), (413000030692267, 68833338448711)], [14, 27]),
      ([(19, 3), (37, 6), (757, 126), (204173, 102086), (1007031797, 5657482)], [12, 29]),
      ([(13, 2), (31, 5), (11317, 1886), (47982882262817, 5997860282852)], [0, 10, 30]),
      ([(5, 2), (33809, 8452), (647573253728957, 323786626864478)], [0, 10, 23, 6]),
      ([(41, 10), (373, 62), (47497, 1979), (214789, 5114), (701329, 58444)], [0, 10, 13, 16]),
      ([(5, 2), (21883797826302542701, 3647299637717090450)], [0, 10, 30]),
      ([(218837978263024836517, 36472996377170806086)], [10, 31]),
      ([(7, 1), (3312031, 552005), (4719547440757, 262197080042)], [10, 17, 13]),
      ([(13, 2), (17, 4), (558626489, 69828311), (1772592449, 221574056)], [0, 7, 33]),
      ([(7, 1), (28349, 14174), (551387497324231, 6126527748047)], [0, 7, 33]),
      ([(53, 26), (2064509228896459649, 129031826806028728)], [7, 34]),
      ([(3677, 1838), (29757735932185057, 2479811327682088)], [0, 5, 23, 11]),
      ([(7, 1), (15631284282685852769, 488477633833932899)], [0, 5, 18, 16]),
      ([(13, 2), (14014519, 2335753), (600580392221, 300290196110)], [0, 5, 4, 30]),
      ([(109469020676611358999, 54734510338305679499)], [0, 3, 30, 6]),
      ([(5, 2), (109, 6), (191, 95), (111593, 27898), (9419457241, 130825795)], [0, 3, 20, 16]),
      ([(5, 2), (113, 14), (387412406740041979, 64568734456673663)], [2, 32, 6]),
      ([(13, 2), (36527, 2609), (3214039, 535673), (143388593, 17923574)], [2, 27, 11]),
      ([(67, 11), (863, 431), (1304239, 217373), (2901883109, 1450941554)], [2, 22, 16]),
      ([(6403899287, 3201949643), (17086306987, 2847717831)], [0, 1, 7, 31])], 0x2424121210100e0e0d232203002100ff1212101010100e0e0e0c0c0b201fff1e1e1e1e0f0f1d1cff1b1b1b1b1b1b1b1b1b1b1b1b1b1a1a1a1a1a1a1a1a1a1a0f0e0e0e0e0d0d0d0d0d0d0d0c0c0c0b0b1908080808080719040403030119100d0d180417121010100f0d0d0d0808080706040403030301ff16161616160f0f15151314020200131212121212121212121212121111111110101010101010101010101010101010100f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0b0b0b0b0b0808080403010a020201ff040209040402020908080808080808080808080808080808070706030306040404030301050101ff04040404040404030303030303030100ff0202010100ff)]

def rows42 : List ℕ :=
  [1, 109418989131512359210, 218837978263024718419, 4052555153018976268, 450283905890997364,
   900567811781994727, 150094635296999122, 300189270593998243, 50031545098999708,
   109469020676611358917, 218888009808123718126, 4102586698117975975, 500315450989997071,
   5559060566555524, 4058114213585531791, 455842966457552887, 55590605665555231, 4108145758684531498,
   505874511556552594, 11118121133111047, 1853020188851842, 4054408173207828109, 452136926079849205,
   51884565287851549, 502168471178848912, 3706040377703683, 4056261193396679950, 205891132094650,
   109419195022644453859, 218838184154156813068, 450489797023092013, 900773702914089376,
   50237436231094357, 109469226567743453566, 500521342122091720, 5764951698650173, 55796496797649880,
   2058911320946491, 452342817211943854, 3911931509798332, 22876792454962, 109419012008304814171,
   5581937359010485, 11140997925566008, 228767924549611, 109419217899436908820, 45753584909923,
   5604814151465446, 7625597484988, 4052562778616461255, 450291531488482351, 50039170696484695,
   4102594323715460962, 500323076587482058, 5566686164040511, 4058121839183016778, 55598231263040218,
   4108153384282016485, 1860645786336829, 3713665975188670, 213516729579637, 30502389939949,
   15251194969975, 450299157085967338, 2541865828330, 109418991673378187539, 150097177162827451,
   300191812459826572, 1855562054680171, 3708582243532012, 5083731656659, 109418994215244015868,
   150099719028655780, 1858103920508500, 847288609444, 109418989978800968653, 218837979110313327862,
   450284753179606807, 150095482585608565, 300190117882607686, 50032392387609151,
   109469021523899968360, 500316298278606514, 5559907855164967, 1853867477461285, 8472886094431,
   50040017985094138, 16098483579418, 282429536482, 150094917726535603, 300189553023534724,
   2824295364811, 564859072963, 94143178828, 4052555247162155095, 150094729440177949, 5559154709734351,
   4058114307728710618, 1853114332030669, 22970935633789, 45847728088750, 7719740663815, 941431788271,
   150095576728787392, 1853961620640112, 8567029273258, 188286357655, 4052555341305333922,
   5559248852913178, 4058114401871889445, 1853208475209496, 7813883842642, 31381059610,
   450283937272056973, 50031576480059317, 205922513154259, 50237467612153966, 22908173514571,
   45784965969532, 7656978544597, 213548110639246, 2573246887939, 5115112716268, 878669669053,
   450284784560666416, 125524238437, 23002316693398, 219667417264, 62762119219, 450283968653116582,
   205953894213868, 7688359604206, 910050728662, 387420490, 50031545486420197, 5559060953976013,
   55590606052975720, 1853020576272331, 3706040765124172, 22877179875451, 94530599317,
   5559155097154840, 188673778144, 5559249240333667, 31768480099, 50031576867479806, 774840979,
   50031545873840686, 5559061341396502, 1853020963692820, 3706041152544661, 22877567295940,
   94918019806, 129140164, 50031545228139871, 205891261234813, 50237436360234520, 847417749607,
   282558676645, 564988213126, 43046722, 4052555153062022989, 450283905934044085, 7625640531709,
   450291531531529072, 15251238016696, 450299157129014059, 2541908875051, 5083774703380, 847331656165,
   450284753222653528, 282472583203, 94186225549, 941474834992, 188329404376, 172186885, 282601723366,
   4782970, 450283905895780333, 22876797237931, 9565939, 531442, 4052555153019507709,
   50031545099531149, 4102586698118507416, 1853020189383283, 51884565288382990, 3706040378235124,
   205891132626091, 847289140885, 1062883, 50031545100062590, 205891133157532, 177148,
   109418989131512536357, 4052555153019153415, 150094635297176269, 300189270594175390,
   50031545099176855, 205891132271797, 109419195022644631006, 847288786591, 50032392387786298,
   129317311, 847417926754, 354295, 150094635297353416, 50031545099354002, 847288963738,
   50032392387963445, 59050, 109418989131512418259, 218837978263024777468, 450283905891056413,
   5559060566614573, 455842966457611936, 11118121133170096, 1853020188910891, 452136926079908254,
   22876792514011, 109419012008304873220, 45753584968972, 7625597544037, 450291531488541400,
   30502389998998, 31381118659, 22908173573620, 62762178268, 129199213, 43105771, 7625640590758,
   172245934, 590491, 118099, 109418989131512477308, 1853020188969940, 22876792573060, 31381177708,
   62762237317, 43164820, 6562, 109418989131512365771, 450283905891003925, 5559060566562085,
   455842966457559448, 1853020188858403, 3706040377710244, 22876792461523, 109419012008304820732,
   45753584916484, 7625597491549, 450291531488488912, 30502389946510, 15251194976536,
   450299157085973899, 2541865834891, 109418991673378194100, 282429543043, 2824295371372, 94143185389,
   22970935640350, 45847728095311, 31381066171, 450283937272063534, 7656978551158, 2573246894500,
   62762125780, 450283968653123143, 7688359610767, 387427051, 5559060953982574, 22877179882012,
   774847540, 129146725, 13123, 450283905891010486, 22876792468084, 45753584923045, 7625597498110,
   450291531488495473, 94143191950, 387433612, 22877179888573, 129153286, 2188, 4052555153018978455,
   50031545099001895, 4102586698117978162, 205891132096837, 22876792457149, 228767924551798,
   847288611631, 94143181015, 22970935635976, 941431790458, 61237, 120286, 730, 109418989131512359939,
   218837978263024719148, 205891132095379, 847288610173, 129140893, 205891261235542, 177877,
   205891132272526, 129318040, 355024, 82, 109418989131512359291, 218837978263024718500,
   50031545098999789, 847288609525, 282429536563, 94143178909, 188286357736, 387420571,
   50031545486420278, 94530599398, 43046803, 847331656246, 94186225630, 188329404457, 531523,
   50031545099531230, 10, 109418989131512359219, 218837978263024718428, 4052555153018976277,
   50031545098999717, 109469020676611358926, 4102586698117975984, 5559060566555533, 205891132094659,
   109419195022644453868, 847288609453, 109418989978800968662, 31381059619, 387420499, 31768480108,
   43046731, 847331656174, 531451, 4052555153019507718, 59059, 118108]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma survive42 {r : ℕ} (h : Miss r) : 2 ^ r % 3 ^ 43 ∈ rows42 := by
  exact lifted (d := 40) h levels42 rows39 rows42 (survive39 h)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Candidates and hints for ternary positions 43 through 44. -/
def levels44 : List Layer :=
  [
    -- ternary position 43
    ([
      ([(229, 38), (1911248718454364353, 22752960933980528)], [42, 0]),
      ([(5, 2), (2179, 121), (30501103492203401, 7625275873050850)], [39, 3]),
      ([(5, 2), (3541, 118), (16381, 2730), (1134925777351, 21017144025)], [0, 36, 5]),
      ([(527270743, 87878457), (622843323643, 103807220607)], [36, 6]),
      ([(5, 2), (13, 2), (1783, 297), (30097, 2508), (94122235409, 23530558852)], [35, 7]),
      ([(7, 1), (191, 95), (1119037, 186506), (438805206991, 14626840233)], [0, 32, 9]),
      ([(5, 2), (7, 1), (17, 4), (19, 3), (23, 11), (127, 7), (751, 125), (16903, 2817), (784171, 130695)], [0, 32, 3, 5]),
      ([(5, 2), (5, 2), (911, 91), (3793, 316), (176413, 29402), (21540553, 897523)], [0, 32, 9]),
      ([(13, 2), (353, 44), (71531667120227921, 8941458390028490)], [32, 10]),
      ([(5, 2), (307, 17), (311, 155), (1375229931146153, 343807482786538)], [0, 29, 12]),
      ([(29, 14), (206682389, 103341194), (54841343561, 6855167945)], [0, 29, 6, 5]),
      ([(3221, 322), (9241957, 1540326), (22054097761, 1837841480)], [0, 27, 14]),
      ([(449, 112), (731096991830503537, 30462374659604314)], [0, 27, 4, 9]),
      ([(5, 2), (5897, 1474), (11133022923902549, 5566511461951274)], [0, 26, 2, 12]),
      ([(19, 3), (11494289, 1436786), (1503066792547, 250511132091)], [0, 26, 0, 14]),
      ([(13, 2), (39887, 19943), (1266971953357003, 211161992226167)], [0, 26, 9, 5]),
      ([(13, 2), (937, 39), (26948277640292497, 2245689803357708)], [26, 16]),
      ([(7, 1), (31, 5), (97, 8), (196159, 32693), (79501303081, 3312554295)], [25, 17]),
      ([(328256967676966614109, 18236498204275923006)], [24, 18]),
      ([(44021, 22010), (14913653367329623, 2485608894554937)], [0, 22, 19]),
      ([(7, 1), (46893855766496101631, 23446927883248050815)], [0, 22, 4, 14]),
      ([(10453, 134), (31403135474435831, 15701567737217915)], [0, 22, 3, 15]),
      ([(184607, 92303), (1778139331568269, 296356555261378)], [0, 22, 19]),
      ([(1549, 258), (27091, 4515), (7822354593043, 1303725765507)], [22, 20]),
      ([(41, 10), (573479, 286739), (13961109446519, 6980554723259)], [0, 17, 14, 9]),
      ([(328256990271716953079, 164128495135858476539)], [0, 17, 9, 14]),
      ([(5, 2), (12670961, 3167740), (5181248170349, 2590624085174)], [0, 17, 4, 19]),
      ([(7, 1), (46893852485044559801, 11723463121261139950)], [0, 17, 24]),
      ([(13, 2), (29, 14), (130868993, 32717248), (6653280631, 1108880105)], [17, 25]),
      ([(17, 4), (17, 4), (8669, 4334), (262045739397997, 43674289899666)], [0, 15, 26]),
      ([(17, 4), (29, 14), (665835649128149309, 332917824564074654)], [0, 15, 10, 15]),
      ([(7, 1), (97, 8), (483441778333907663, 241720889166953831)], [0, 15, 6, 19]),
      ([(13, 2), (113, 14), (223456070384303513, 55864017596075878)], [14, 28]),
      ([(149, 74), (10193, 2548), (37567, 6261), (5753328151, 958888025)], [12, 30]),
      ([(5, 2), (5, 2), (13, 2), (853, 142), (859, 143), (98347, 16391), (14016103, 2336017)], [11, 31]),
      ([(5, 2), (2068439069, 1034219534), (63479165969, 7934895746)], [0, 9, 32]),
      ([(853, 142), (385354339156422197, 192677169578211098)], [0, 9, 26, 5]),
      ([(5, 2), (19, 3), (19, 3), (51593, 6449), (3524893298621, 1762446649310)], [0, 9, 16, 15]),
      ([(13, 2), (142391, 71195), (177332399612189, 88666199806094)], [10, 17, 14]),
      ([(1018477, 169746), (644603594179421, 322301797089710)], [0, 7, 34]),
      ([(24007, 4001), (46679, 23339), (293325519601, 24443793300)], [0, 7, 28, 5]),
      ([(353, 44), (401, 100), (6125023, 1020837), (378605729, 94651432)], [0, 7, 19, 14]),
      ([(163, 27), (1913, 239), (1052716375489243, 175452729248207)], [0, 7, 14, 19]),
      ([(17, 4), (2663, 1331), (7250932548318449, 1812733137079612)], [0, 7, 9, 24]),
      ([(7, 1), (7, 1), (149, 74), (206021, 103010), (218232849697, 9093035404)], [8, 18, 15]),
      ([(5, 2), (7, 1), (9378770496986773709, 4689385248493386854)], [7, 35]),
      ([(9924950369, 2481237592), (33073915253, 16536957626)], [6, 36]),
      ([(42257107, 2347617), (7768088984287, 431560499127)], [4, 38]),
      ([(13, 2), (17, 4), (1485325644319172297, 64714432045973)], [2, 40])], 0x3030303030303030303030303030303030303030302f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2d2d2d2d2d2d2d2d2d2d2d2d2d1c2b2b2a2c2c292928271c2b2b2b2b171717171717172a2a2a1212101028272928272929290808282728002723171726080023211c25231c1717172525252300230808072423240000232222222222222222222222222222222222212121212121212121212121202020201c1c1f1f1f12111110101e1e1e1e1d011d1c1c1c1c1c1c1c1b1b1b1b1b1b1b17171a1a1a1a190808181804ff1717171717171717171717171717171717171717171616161616161111111115141408011303011312121212121111111111111111111111111111101010101010101010100fff0e0d080804040105040404ff01ff0c0b000b0c0c000b08080804090404040a0a00000908080808080808070404040601050404040404030302ff010000ff),
    -- ternary position 44
    ([
      ([(113, 14), (233, 29), (331, 5), (225997088935537, 4708272686157)], [44]),
      ([(13, 2), (3469, 578), (31189, 5198), (340579, 56763), (2740987, 50759)], [43, 0]),
      ([(103, 17), (12967, 2161), (819249080612491, 136541513435415)], [42, 1]),
      ([(2068721869, 344786978), (477987627121, 19916151130)], [39, 4]),
      ([(5, 2), (13, 2), (13, 2), (237879293, 118939646), (4901402797, 816900466)], [37, 6]),
      ([(181, 30), (977, 244), (5569654522633319, 2784827261316659)], [36, 7]),
      ([(868327, 144721), (1134159059580907, 189026509930151)], [35, 8]),
      ([(5, 2), (269, 134), (7559, 3779), (96861281903203, 16143546983867)], [0, 31, 11]),
      ([(5, 2), (13, 2), (71, 35), (149, 74), (167, 83), (1948021, 324670), (4402199, 2201099)], [0, 29, 2, 10]),
      ([(7, 1), (24067613, 12033806), (5845276454503, 974212742417)], [0, 29, 1, 11]),
      ([(7, 1), (13, 2), (73, 3), (41851, 2325), (3542135134051, 590355855675)], [28, 15]),
      ([(984770909809208717869, 164128484968201452978)], [27, 16]),
      ([(23, 11), (29, 14), (89, 11), (16588999170285631, 552966639009521)], [0, 25, 5, 11]),
      ([(2389, 398), (501967, 83661), (821190455807, 410595227903)], [0, 25, 17]),
      ([(5, 2), (5, 2), (13, 2), (3030064317018153361, 21042113312626065)], [25, 18]),
      ([(984770902466040769363, 164128483744340128227)], [24, 19]),
      ([(29, 14), (1074614741, 537307370), (31599805981, 5266634330)], [23, 20]),
      ([(19, 3), (151, 5), (23879, 11939), (14374360252471, 2395726708745)], [0, 21, 3, 17]),
      ([(137, 34), (1733, 866), (4147783482701081, 207389174135054)], [0, 21, 21]),
      ([(5, 2), (13, 2), (91703, 45851), (645049, 26877), (256122689, 4001917)], [0, 17, 14, 10]),
      ([(13, 2), (997, 166), (75979546499836901, 1519590929996738)], [0, 17, 25]),
      ([(5, 2), (5021, 502), (282869, 141434), (138672270641, 8667016915)], [17, 26]),
      ([(7, 1), (13, 2), (73, 3), (149, 74), (1600877, 800438), (621479377, 17263316)], [16, 27]),
      ([(12524555543, 6262277771), (78627213461, 7862721346)], [12, 31]),
      ([(14887, 2481), (809261, 404630), (81740898647, 40870449323)], [11, 32]),
      ([(7, 1), (13, 2), (10821658265753970241, 901804855479497520)], [10, 33]),
      ([(37, 6), (857, 214), (34877, 17438), (219847, 36641), (4050377, 1012594)], [0, 7, 24, 10]),
      ([(5, 2), (196954551040760018257, 16412879253396668188)], [0, 7, 23, 11]),
      ([(431, 43), (4219, 703), (983429, 491714), (550687733, 275343866)], [0, 7, 17, 17]),
      ([(19, 3), (676919, 30769), (76567576748473, 3190315697853)], [0, 7, 13, 21]),
      ([(984770902183998666493, 868404675647265138)], [8, 9, 25]),
      ([(13, 2), (47, 23), (353, 44), (4565825318562943, 760970886427157)], [7, 36]),
      ([(101, 50), (239, 119), (40795844988757249, 87170608950336)], [6, 37]),
      ([(7, 1), (13, 2), (53, 26), (73, 3), (7873, 656), (355266971789, 177633485894)], [4, 39]),
      ([(7, 1), (17, 4), (139, 23), (251809, 5246), (236429840089, 19702486674)], [0, 1, 27, 13]),
      ([(7, 1), (7, 1), (1009, 84), (19918102428834341, 9959051214417170)], [0, 1, 15, 25])], 0x1919171716162323000e0e22220006060603020200212121212121212121212121212121212120202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f151e1e100b0b0a0a04010015140a1a001d1d1d1d1d1d1d1010100f0f1c1c0b0b0b0b0b0b0b0a0a0a1b1b1a1a1a04020100191919191919191919191919191919191919191919191919191919191919191919191919191818181818181818181818181818181818171717171717171717171717000a04001616161616161616161616161616161616161615151515151515141414141414140600101010100a070013130601010012121212121010100e0e11110b0b0a0a06000604001010101010101010101010101010101010101010100f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0d0d0d0d0c0c050502000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a0a0a0a0909090808080606060404020201000707060604030000060606040301000606060606050504040404030202010100)]

def rows44 : List ℕ :=
  [1, 984770902183611232882, 328256967394537077628, 656513934789074155255, 109418989131512359210,
   218837978263024718419, 4052555153018976268, 450283905890997364, 328707251300428074991,
   656964218694965152618, 900567811781994727, 150094635296999122, 300189270593998243,
   50031545098999708, 109469020676611358917, 218888009808123718126, 4102586698117975975,
   500315450989997071, 5559060566555524, 984776461244177788405, 328262526455103633151,
   4058114213585531791, 455842966457552887, 55590605665555231, 4108145758684531498, 505874511556552594,
   11118121133111047, 984782020304744343928, 1853020188851842, 984772755203800084723,
   4054408173207828109, 452136926079849205, 51884565287851549, 502168471178848912, 3706040377703683,
   4056261193396679950, 205891132094650, 984771108074743327531, 328257173285669172277,
   109419195022644453859, 218838184154156813068, 450489797023092013, 900773702914089376,
   50237436231094357, 109469226567743453566, 500521342122091720, 5764951698650173,
   328262732346235727800, 55796496797649880, 2058911320946491, 452342817211943854, 3911931509798332,
   22876792454962, 328256990271329532589, 109419012008304814171, 5581937359010485, 11140997925566008,
   228767924549611, 328257196162461627238, 109419217899436908820, 45753584909923,
   328257013148121987550, 5604814151465446, 7625597484988, 328256975020134562615,
   656513942414671640242, 4052562778616461255, 450291531488482351, 328707258926025559978,
   656964226320562637605, 50039170696484695, 4102594323715460962, 500323076587482058, 5566686164040511,
   328262534080701118138, 4058121839183016778, 55598231263040218, 4108153384282016485,
   1860645786336829, 3713665975188670, 213516729579637, 30502389939949, 15251194969975,
   328256982645732047602, 656513950040269125229, 450299157085967338, 328707266551623044965,
   2541865828330, 984770904725477061211, 109418991673378187539, 150097177162827451, 300191812459826572,
   1855562054680171, 3708582243532012, 5083731656659, 109418994215244015868, 150099719028655780,
   1858103920508500, 847288609444, 109418989978800968653, 218837979110313327862, 450284753179606807,
   150095482585608565, 300190117882607686, 50032392387609151, 109469021523899968360,
   500316298278606514, 5559907855164967, 1853867477461285, 8472886094431, 50040017985094138,
   16098483579418, 282429536482, 150094917726535603, 300189553023534724, 2824295364811, 564859072963,
   94143178828, 328256967488680256455, 4052555247162155095, 150094729440177949, 5559154709734351,
   328262526549246811978, 4058114307728710618, 1853114332030669, 22970935633789, 45847728088750,
   7719740663815, 941431788271, 150095576728787392, 1853961620640112, 8567029273258, 188286357655,
   4052555341305333922, 5559248852913178, 4058114401871889445, 1853208475209496, 7813883842642,
   31381059610, 984770902214992292491, 450283937272056973, 50031576480059317, 205922513154259,
   984771108106124387140, 50237467612153966, 22908173514571, 45784965969532, 7656978544597,
   213548110639246, 2573246887939, 5115112716268, 878669669053, 450284784560666416, 125524238437,
   23002316693398, 219667417264, 62762119219, 450283968653116582, 205953894213868, 7688359604206,
   910050728662, 387420490, 984770902183998653371, 328256967394924498117, 656513934789461575744,
   50031545486420197, 5559060953976013, 55590606052975720, 1853020576272331, 984772755204187505212,
   3706040765124172, 22877179875451, 94530599317, 5559155097154840, 188673778144, 5559249240333667,
   31768480099, 984770902215379712980, 50031576867479806, 774840979, 50031545873840686,
   5559061341396502, 1853020963692820, 3706041152544661, 22877567295940, 94918019806, 129140164,
   50031545228139871, 205891261234813, 50237436360234520, 847417749607, 282558676645, 564988213126,
   43046722, 328256967394580124349, 4052555153062022989, 450283905934044085, 328707251300471121712,
   7625640531709, 450291531531529072, 15251238016696, 450299157129014059, 2541908875051, 5083774703380,
   847331656165, 450284753222653528, 282472583203, 94186225549, 941474834992, 188329404376, 172186885,
   282601723366, 4782970, 984770902183616015851, 450283905895780333, 22876797237931, 9565939,
   984770902183620798820, 531442, 4052555153019507709, 50031545099531149, 4102586698118507416,
   1853020189383283, 51884565288382990, 3706040378235124, 205891132626091, 847289140885, 1062883,
   50031545100062590, 205891133157532, 177148, 109418989131512536357, 4052555153019153415,
   150094635297176269, 300189270594175390, 50031545099176855, 205891132271797, 109419195022644631006,
   847288786591, 50032392387786298, 129317311, 847417926754, 354295, 150094635297353416,
   50031545099354002, 847288963738, 50032392387963445, 59050, 328256967394537136677,
   109418989131512418259, 218837978263024777468, 450283905891056413, 5559060566614573,
   328262526455103692200, 455842966457611936, 11118121133170096, 1853020188910891, 452136926079908254,
   22876792514011, 328256990271329591638, 109419012008304873220, 45753584968972, 328257013148122046599,
   7625597544037, 450291531488541400, 30502389998998, 31381118659, 22908173573620, 62762178268,
   129199213, 43105771, 328256967394580183398, 7625640590758, 172245934, 590491, 118099,
   328256967394537195726, 109418989131512477308, 1853020188969940, 22876792573060, 31381177708,
   62762237317, 43164820, 328256967394580242447, 6562, 984770902183611239443, 328256967394537084189,
   109418989131512365771, 450283905891003925, 5559060566562085, 328262526455103639712,
   455842966457559448, 1853020188858403, 3706040377710244, 22876792461523, 109419012008304820732,
   45753584916484, 7625597491549, 328256975020134569176, 450291531488488912, 30502389946510,
   15251194976536, 328256982645732054163, 450299157085973899, 2541865834891, 109418991673378194100,
   282429543043, 2824295371372, 94143185389, 22970935640350, 45847728095311, 31381066171,
   450283937272063534, 7656978551158, 2573246894500, 62762125780, 450283968653123143, 7688359610767,
   387427051, 984770902183998659932, 5559060953982574, 22877179882012, 774847540, 129146725, 13123,
   984770902183611246004, 328256967394537090750, 450283905891010486, 22876792468084, 45753584923045,
   7625597498110, 450291531488495473, 94143191950, 387433612, 22877179888573, 129153286, 2188,
   4052555153018978455, 50031545099001895, 4102586698117978162, 205891132096837, 22876792457149,
   228767924551798, 847288611631, 94143181015, 22970935635976, 941431790458, 61237, 120286, 730,
   109418989131512359939, 218837978263024719148, 205891132095379, 847288610173, 129140893,
   205891261235542, 177877, 205891132272526, 129318040, 355024, 82, 109418989131512359291,
   218837978263024718500, 50031545098999789, 847288609525, 282429536563, 94143178909, 188286357736,
   387420571, 50031545486420278, 94530599398, 43046803, 847331656246, 94186225630, 188329404457,
   531523, 50031545099531230, 10, 984770902183611232891, 109418989131512359219, 218837978263024718428,
   4052555153018976277, 50031545098999717, 109469020676611358926, 4102586698117975984,
   5559060566555533, 984776461244177788414, 205891132094659, 109419195022644453868, 847288609453,
   109418989978800968662, 31381059619, 984770902214992292500, 387420499, 31768480108, 43046731,
   847331656174, 531451, 4052555153019507718, 59059, 118108]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma survive44 {r : ℕ} (h : Miss r) : 2 ^ r % 3 ^ 45 ∈ rows44 := by
  exact lifted (d := 43) h levels44 rows42 rows44 (survive42 h)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The remaining exponent classes, modulo 2 · 3^44. -/
def exceptions : List ℕ :=
  [0, 656513934789074155254, 875351913052098873672, 1750703826104197747344, 1604811840595514601732,
   1240081876823806737702, 424167439349319515946, 265967693746282442412, 1141319606798381316084,
   47129715483257723994, 531935387492564884824, 1401683767493575791312, 833825730619929116862,
   467227922497858597104, 102497958726150733074, 1707309799321665334806, 891395361847178113050,
   733195616244141039516, 927266126662972051128, 1583780061452046206382, 1802618039715070924800,
   1351433566012291567074, 1193233820409254493540, 1394494049160830648232, 1818661488510150164178,
   1660461742907113090644, 1854532253325944102256, 541504383747795791748, 1622116578465805660884,
   309088708887657350376, 76742213447902711068, 1888084272212088103296, 119802696596441792226,
   385770390342724234638, 1274691352564388856006, 1698858791913708371952, 180235175385089517876,
   836749110174163673130, 1055587088437188391548, 1785047015980604119608, 1420317052208896255578,
   446202869131371960288, 712170562877654402700, 647463097882948114980, 282733134111240250950,
   913430791629230557392, 1107501302048061569004, 13311410732937976914, 1574729224545920166108,
   1802351753850895178760, 98777643229955155410, 1454926527949478373882, 676540065387417435018,
   1551891978439516308690, 311810101615709570988, 1603806192050389486146, 561530514346139071512,
   856775240772506952894, 1732127153824605826566, 492045277000799088864, 1353080130774834870036,
   258890239459711277946, 310804453070584455402, 225513355129139145006, 1100865268181238018678,
   6675376866114426588, 649680794478458660952, 491481048875421587418, 1366832961927520461090,
   272643070612396869000, 692741277626997742110, 1116908716976317258056, 958708971373280184522,
   1152779481792111196134, 58589590476987604044, 1576946921141430712080, 1620007404289969793238,
   74633039272066843422, 1847629933594944805890, 1500204707693528001012, 405748530514228662882,
   902053420516556580024, 451026710258278290012, 1326378623310377163684, 232188731995253571594,
   716994404004560732424, 1592346317056659606096, 1388198987954528025510, 75171118376379715002,
   1023469024182820161480, 820340951080881351060, 252482914207234676610, 1040773762053111220632,
   693348536151694415754, 806856171541833585258, 442126207770125721228, 238998134668186910808,
   459430945640416780380, 462732995984842675170, 98003032213134811140, 1702814872808649412872,
   728700689731125117582, 1864416763478418466482, 1296558726604771792032, 929960918482701272274,
   565230954710993408244, 1195928612228983714686, 1389999122647814726298, 115307770083425870292,
   688246351113981820176, 1155474273611840417280, 913759706243120965182, 810758266784021713644,
   242900229910375039194, 1644583997403950830506, 229415450371327273392, 1621516533568043427288,
   1583280625172822215056, 489090733857698622966, 37906260154919265240, 1015422588299175540606,
   541004947468571800422, 1416356860520670674094, 965172386817891316368, 1235855399271405410178,
   290278886193017184312, 966818951580434619330, 1808793980301961360062, 76471816790442424464,
   1478155584284018215776, 1698588395256248085348, 301985171919581569470, 1197019445978421964350,
   1621186885327741480296, 154743768274171549716, 578911207623491065662, 849594220077005159472,
   1422532801107561109356, 1840788077969089048860, 527760208390940738352, 137213967348149025510,
   338474196099725180202, 51481448986956100974, 707995383776030256228, 518709371484814698078,
   547786338989284018116, 1224326404376701453134, 96759628731005728104, 276994804116095245980,
   1259445261556394608608, 678102445143700168356, 333979269586709258268, 599946963332991700680,
   1454526898774688798154, 161525159794883767410, 1068265719580288547448, 1055520416781881476704,
   1321488110528163919116, 1235755592166970994580, 1281033771911020621710, 1518253412766724151874,
   1915519192925716039284, 602491323347567728776, 821329301610592447194, 1696681214662691320866,
   413205311056352170626, 873243515221465624650, 1340471437719324221754, 1568093967024299234406,
   255066097446150923898, 1220668741122882429528, 622517453945911008540, 1650834668321885076588,
   608558990617634661954, 1386150143718054113892, 343874466013803699258, 514263148479624074544,
   1170777083268698229798, 981491070977482671648, 459812813990633821494, 927040736488492418598,
   1387078940653605872622, 112387588089217016616, 1734504166555022677500, 1136352879378051256512,
   316704943977372146808, 137735103685450723542, 604963026183309320646, 317970279070540241418,
   785198201568398838522, 965198063442001262742, 1070070025060041725196, 32863142067410261088,
   355000410116140924890, 1230352323168239798562, 779167849465460440836, 620968103862423367302,
   1496320016914522240974, 1674703656560403661986, 1940671350306686104398, 1024865098637443933320,
   1290832792383726375732, 138387557475154348668, 1891316509201390238208, 939310060691552888070,
   1205277754437835330482, 1862798163219426556458, 1514113595939643624000, 128881442147833121418,
   703684977395923857348, 1535011191505842063066, 1194843794832474516882, 216810336078733096674,
   873324270867807251928, 482778029825015539086, 1258080365237858395722, 997162483593855496032,
   1653676418382929651286, 902965826733435488322, 1327133266082755004268, 1370193749231294085426,
   1794361188580613601372, 1868568470410166993952, 366254588540803125294, 864629309719676033820,
   1447930965890232870228, 1099731128971995721080, 1828999117302778379862, 326685235433414511204,
   769152415864061160036, 982094885357123719134, 617364921585415855104, 1406262324706443235080,
   414236848483477044684, 1815920615977052835996, 1449322807854982316238, 1283906715332782525020,
   919176751561074660990, 43144113848390602992, 510372036346249200096, 867457363004476523604,
   293236555267451271492, 1321420011282028336410, 753561974408381661960, 1788647933779886933514,
   950327276646941894718, 1417555199144800491822, 1793868551886861103392, 699678660571737511302,
   1429138588115153239362, 1064408624343445375332, 90294441265921080042, 1845782765497734280848,
   751592874182610688758, 142208654876794257498, 1897696979108607458304, 1811173289757152162544,
   107599179136212139194, 1672505536035431211174, 578315644720307619084, 1307775572263723347144,
   1551142520184001318956, 456952628868877726866, 1753414213269717805986, 49840102648777782636,
   1632051197418287913768, 1647810087618436627338, 1526447071767006735120, 845237688560937996030,
   659030124611306813832, 1797623777770341930054, 703433886455218337964, 881817526101099758976,
   1486223049936013336710, 372579744565043979120, 566472205913791732668, 1441824118965890606340,
   201742242142083868638, 948506907555790655850, 1616747913190736978976, 1643190880598882935164,
   93853816127677516644, 1052807978184541577964, 1928159891236640451636, 1411564767290990480142,
   98536897712842169634, 317374875975866888052, 1046834803519282616112, 1677532461037272922554,
   490865744177309353518, 1366217657229408227190, 756833437923591795930, 1761179027708837593188,
   141251483759462240472, 1342934999973906279102, 978205036202198415072, 1274305232656822078062,
   75660308607147435954, 951012221659246309626, 341628002353429878366, 7030541290063234914,
   709297654290526857528, 1584649567342625731200, 975265348036809299940, 1622777215852116954000,
   1258047252080409089970, 1872708773657165080740, 114379417851069088836, 908765501290641191754,
   840135733973556990714, 771505966656472789674, 1900478946746614872600, 196904836125674849250,
   564574488062771828412, 142149590940518880696, 1732879191413165109804, 29305080792225086454,
   396974732729322065616, 1802843642077431735060, 489815772499283424552, 882144618963750608436,
   1734213874760347534020, 135924814581223043412, 1770679692473432003622, 1297109643723967174650,
   1953623578513041329904, 202919752408843582560, 1563077337470249617062, 1796337913280529648060,
   326024378469869655708, 150491197331339688612, 416458891077622131024, 1526107169616307880472,
   37957525510323273102, 537185795066885746512, 522512962538314396860, 1782159010191675442980,
   236784645173772493164, 644575092094019438352, 1068742531443338954298, 383398622252334207936,
   1626741189309526416864, 227980801370185181820, 1046942867060031973212, 825116414569393961556,
   669698593687244935440, 89900271437750491788, 1941613546429942906158, 920572800463172713140,
   1368458886228193427436, 1003728922456485563406, 638998958684777699376, 1751822134715221755732,
   681102136751951117718, 666689497495382437938, 1050052745982410766234, 1558605980522269391886,
   94004079232644542430, 381011967218094680808, 597756551022574691562, 1898246364248568755376,
   1533516400476860891346, 1168786436705153027316, 847116956081984244444, 871080942397279446198,
   899343955509064830396, 908764959879659958462, 1888825359877973627310, 820497466488360521358,
   1738909862688998476188, 1922134521077243478216, 1162783585795514977152, 257194818534794955984,
   1499838568181484411636, 1836893550567453846120, 1437577329288095390934, 386447921121510880002,
   1606468195163772808872, 293440325585624498364, 585224296602990789588, 1533522202409431236066,
   1058022397788538020738, 1259282626540114175430, 238038727979332156146, 710836829164879387296,
   911378086083181027680, 1567892020872255182934, 48858269208503788050, 997156175014944234528,
   667970592578645843508, 1616268498385086289986, 1790547002960681713758, 477519133382533403250,
   1624750867469488627518, 1776409234042245722268, 1340750539376575887606, 304991613118993491834,
   1131582546683552598360, 583136749308317810226, 1254271211079763998552, 437360635696556893740]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma restricted {r : ℕ} (h : Miss r) : r % (2 * 3 ^ 44) ∈ exceptions := by
  exact exponent_list h rows44 exceptions (survive44 h) (by decide +kernel) (by decide +kernel)

/-! ## Checking the surviving representatives in the first period -/

def period : ℕ := 2 * 3 ^ 44

def representative (a : ℕ) : ℕ := if a = 0 then period else a

def direct (r k : ℕ) : Bool :=
  decide (2 < k ∧ k < 2 ^ 72 ∧ Nat.gcd (modPower 2 k 72 r + 2) k = 1) &&
    fits 46 ((modPower 2 (3 ^ 46) 72 r + 1) % 3 ^ 46) (k - 1)

lemma direct_sound {r k : ℕ} (hr : Miss r) (h : direct r k) : False := by
  rw [direct, Bool.and_eq_true, decide_eq_true_eq, modPower_eq, modPower_eq] at h
  obtain ⟨⟨hk, hu, hg⟩, hf⟩ := h
  have hm : 2 ^ r ≡ 2 ^ r % k [MOD k] := (Nat.mod_mod _ _).symm
  have hc : (2 ^ r + 2).Coprime k := (hm.add_right 2).gcd_eq.trans hg
  have hm' : 2 ^ r ≡ 2 ^ r % 3 ^ 46 [MOD 3 ^ 46] := (Nat.mod_mod _ _).symm
  exact hr.ne (exact_of_witness (by have := hr.large; omega) hr.six
    (witness_of_prefix hk (hu.trans_le (Nat.pow_le_pow_right (by decide) hr.large)) hc hm' hf))

def checkRepresentatives : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, k :: ks => direct (representative a) k && checkRepresentatives xs ks

lemma checkRepresentatives_sound {xs ks : List ℕ} (h : checkRepresentatives xs ks)
    {a : ℕ} (ha : a ∈ xs) : ¬Miss (representative a) := by
  induction xs generalizing ks with
  | nil => contradiction
  | cons b xs ih =>
    cases ks with
    | nil => simp [checkRepresentatives] at h
    | cons k ks =>
      rw [checkRepresentatives, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with he | hmem
      · subst b
        exact fun hmiss => direct_sound hmiss h.1
      · exact ih h.2 hmem

/-- One index for the least positive representative of each remaining class. -/
def representativesIndex : List ℕ :=
  [2954312706550833698645, 984770902183611232883, 328256967394537077629, 328256967394537077629,
   109418989131512359211, 109418989131512359211, 4052555153018976269, 450283905890997365,
   450283905890997365, 450283905890997365, 450283905890997365, 150094635296999123, 150094635296999123,
   50031545098999709, 50031545098999709, 50031545098999709, 50031545098999709, 50031545098999709,
   5559060566555525, 5559060566555525, 5559060566555525, 5559060566555525, 5559060566555525,
   5559060566555525, 5559060566555525, 5559060566555525, 5559060566555525, 5559060566555525,
   1853020188851843, 984770902183611232883, 1853020188851843, 452136926079849205, 50031545098999709,
   1853020188851843, 3706040377703683, 1853020188851843, 205891132094651, 205891132094651,
   205891132094651, 205891132094651, 205891132094651, 205891132094651, 205891132094651,
   205891132094651, 205891132094651, 205891132094651, 205891132094651, 205891132094651,
   205891132094651, 205891132094651, 205891132094651, 205891132094651, 22876792454963, 22876792454963,
   22876792454963, 22876792454963, 22876792454963, 22876792454963, 22876792454963, 22876792454963,
   22876792454963, 22876792454963, 22876792454963, 2954312706550833698645, 7625597484989,
   7625597484989, 7625597484989, 7625597484989, 7625597484989, 7625597484989, 7625597484989,
   50031545098999709, 7625597484989, 7625597484989, 7625597484989, 7625597484989, 7625597484989,
   7625597484989, 7625597484989, 7625597484989, 7625597484989, 7625597484989, 7625597484989,
   7625597484989, 7625597484989, 7625597484989, 15251194969975, 2541865828331, 2541865828331,
   2541865828331, 2541865828331, 2541865828331, 2541865828331, 2541865828331, 2541865828331,
   2541865828331, 2541865828331, 2541865828331, 847288609445, 847288609445, 847288609445, 847288609445,
   847288609445, 847288609445, 847288609445, 847288609445, 847288609445, 847288609445, 847288609445,
   847288609445, 847288609445, 7625597484989, 282429536483, 282429536483, 282429536483, 282429536483,
   282429536483, 94143178829, 94143178829, 94143178829, 94143178829, 94143178829, 94143178829,
   94143178829, 94143178829, 94143178829, 94143178829, 94143178829, 94143178829, 94143178829,
   94143178829, 94143178829, 94143178829, 94143178829, 94143178829, 94143178829, 94143178829,
   94143178829, 31381059611, 31381059611, 31381059611, 31381059611, 31381059611, 31381059611,
   31381059611, 22876792454963, 31381059611, 31381059611, 31381059611, 31381059611, 2541865828331,
   31381059611, 31381059611, 31381059611, 31381059611, 31381059611, 31381059611, 62762119219,
   31381059611, 31381059611, 31381059611, 387420491, 387420491, 387420491, 387420491, 387420491,
   387420491, 387420491, 387420491, 387420491, 387420491, 387420491, 387420491, 387420491, 387420491,
   387420491, 387420491, 387420491, 387420491, 387420491, 387420491, 387420491, 387420491, 387420491,
   387420491, 774840979, 129140165, 50031545098999709, 129140165, 129140165, 129140165, 282429536483,
   129140165, 43046723, 43046723, 43046723, 43046723, 43046723, 43046723, 43046723, 43046723, 43046723,
   43046723, 43046723, 43046723, 43046723, 43046723, 43046723, 43046723, 43046723, 43046723, 43046723,
   4782971, 4782971, 4782971, 4782971, 4782971, 4782971, 531443, 531443, 50031545098999709, 531443,
   531443, 531443, 531443, 531443, 531443, 531443, 531443, 1062883, 177149, 177149, 177149, 177149,
   177149, 177149, 177149, 177149, 177149, 177149, 177149, 177149, 177149, 177149, 177149, 177149,
   177149, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051,
   59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051,
   59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 59051, 6563, 6563, 6563, 6563, 6563,
   6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563,
   6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563,
   6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 6563, 2189,
   2189, 2189, 2189, 205891132094651, 2189, 2189, 2189, 94143178829, 2189, 2189, 2189, 2189, 731, 731,
   731, 731, 731, 129140165, 731, 731, 731, 731, 731, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83,
   83, 83, 83, 83, 83, 11, 11, 11, 109418989131512359219, 11, 11, 50031545098999709, 50031545098999709,
   11, 11, 11, 11, 11, 847288609445, 11, 11, 11, 11, 43046723, 11, 11, 531451, 11, 11]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma reps_checked : checkRepresentatives exceptions representativesIndex := by decide +kernel

lemma not_miss_first {r : ℕ} (h : Miss r) (hu : r ≤ period) : False := by
  have hr := h.large
  have hm : representative (r % period) = r := by
    rcases hu.eq_or_lt with he | he
    · rw [he, Nat.mod_self]
      rfl
    · rw [Nat.mod_eq_of_lt he, representative]
      split <;> omega
  exact checkRepresentatives_sound reps_checked (restricted h) (hm.symm ▸ h)

/-- The sum of the first d base-three digits, starting with the units. -/
def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => x % 3 + weight d (x / 3)

lemma weight_eq (d x : ℕ) :
    weight d (x % 3 ^ d) = ∑ i ∈ Finset.range d, x / 3 ^ i % 3 := by
  induction d generalizing x with
  | zero => simp [weight]
  | succ d ih =>
    rw [weight, Nat.pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih,
      Finset.sum_range_succ']
    simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ', pow_zero, Nat.div_one]
    exact add_comm _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma rows_weight : rows44.all (fun x => decide (weight 45 x ≤ 5)) := by decide +kernel

lemma miss_weight {r : ℕ} (h : Miss r) :
    ∑ i ∈ Finset.range 45, 2 ^ r / 3 ^ i % 3 ≤ 5 := by
  rw [← weight_eq]
  exact of_decide_eq_true (List.all_eq_true.mp rows_weight _ (survive44 h))

lemma mk_miss {r : ℕ} (hr : 0 < r) (h6 : r % 6 = 0)
    (hn : gcdCoprimeBand (2 ^ r + 2) ≠ 2 ^ (r + 2) + 8) : Miss r :=
  ⟨le_of_not_gt (fun hs => hn (small_r hr h6 hs)), h6, hn⟩

end Band

/-- An unconditional range check. The exponent can be as large as
1,969,541,804,367,222,465,762. Only small modular powers are evaluated. -/
theorem gcdCoprimeBand_two_pow_add_two_first_period (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (hu : r ≤ 2 * 3 ^ 44) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 :=
  by_contra fun h => not_miss_first (mk_miss hr h6 h) hu

/-- All exponents outside the explicitly listed classes are settled. -/
theorem gcdCoprimeBand_two_pow_add_two_outside (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (hout : r % (2 * 3 ^ 44) ∉ Band.exceptions) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 :=
  by_contra fun h => hout (restricted (mk_miss hr h6 h))

/-- A short sufficient condition that does not involve the table of classes. -/
theorem gcdCoprimeBand_two_pow_add_two_of_digit_sum (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (hs : 6 ≤ ∑ i ∈ Finset.range 45, 2 ^ r / 3 ^ i % 3) :
    gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 := by
  by_contra h
  have := miss_weight (mk_miss hr h6 h)
  omega

/-- A counterexample would have to occur beyond the first period, in at
most 401 out of 3^43 admissible residue classes. Its lowest 45 ternary
digits in 2^r have total weight at most five. -/
theorem gcdCoprimeBand_two_pow_add_two_exceptions :
    ∃ E : Finset ℕ, E.card ≤ 401 ∧ ∀ r : ℕ, 0 < r → r % 6 = 0 →
      gcdCoprimeBand (2 ^ r + 2) ≠ 2 ^ (r + 2) + 8 →
        2 * 3 ^ 44 < r ∧ r % (2 * 3 ^ 44) ∈ E ∧
        (r % 54 = 0 ∨ r % 270 = 186) ∧
        (∑ i ∈ Finset.range 45, 2 ^ r / 3 ^ i % 3) ≤ 5 := by
  refine ⟨Band.exceptions.toFinset, ?_, ?_⟩
  · exact (List.toFinset_card_le Band.exceptions).trans (by decide +kernel)
  intro r hr h6 hn
  have h := mk_miss hr h6 hn
  refine ⟨lt_of_not_ge (not_miss_first h), List.mem_toFinset.mpr (restricted h), ?_,
    miss_weight h⟩
  by_contra! he
  exact hn (gcdCoprimeBand_two_pow_add_two_mod270 r hr h6 he.1 he.2)

/-- In the progression 186 modulo 270 only 24 of the exponent residues
modulo 2 · 3^44 can still give an exception. -/
theorem gcdCoprimeBand_two_pow_add_two_186 :
    ∃ E : Finset ℕ, E.card ≤ 24 ∧ ∀ r : ℕ, r % 270 = 186 →
      r % (2 * 3 ^ 44) ∉ E → gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8 := by
  let xs := Band.exceptions.filter fun a => a % 54 = 24
  refine ⟨xs.toFinset, ?_, ?_⟩
  · apply (List.toFinset_card_le xs).trans
    unfold xs
    decide +kernel
  intro r h hE
  apply gcdCoprimeBand_two_pow_add_two_outside r (by omega) (by omega)
  intro hm
  apply hE
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨hm, decide_eq_true ?_⟩
  rw [Nat.mod_mod_of_dvd _ (by decide : 54 ∣ 2 * 3 ^ 44)]
  omega

end Arxiv.«2612.11603»

#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_up_to_three
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_bounded
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_iff
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_of_first
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_of_minFac
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_of_prime
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_mod270
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_first_period
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_outside
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_of_digit_sum
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_exceptions
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_factorization
#print axioms Arxiv.«2612.11603».gcdCoprimeBand_two_pow_add_two_186
#print axioms Arxiv.«2612.11603».no_bounded_witness_mod54
#print axioms Arxiv.«2612.11603».no_bounded_witness_mod270
