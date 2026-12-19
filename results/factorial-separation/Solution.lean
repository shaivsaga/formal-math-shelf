import Mathlib

/-!
# Quadratic separation between factorials and perfect powers

For exponents divisible by 5 and 8 ≤ n ≤ 30000, a residue sieve applies
directly to the absolute difference. Below the cutoff, every surviving gap
is itself a fifth power. A fixed divisor of 100! then rules out the survivors.

For exponents divisible by 256, quadratic reciprocity and a bound for the
prime divisors of an arithmetic progression give the same inequality for
all n ≥ 8. This second proof is independent of the fifth-power sieve.

Both statements strengthen the gap considered in arXiv:2610.25661 in their
respective ranges.
-/

namespace Arxiv.«2610.25661»

/-- Boolean bounded universal quantification, with zero included. -/
private def checkAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && checkAll f n

private lemma checkAll_iff {f : ℕ → Bool} {n : ℕ} :
    checkAll f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [checkAll]
  | succ n ih =>
    rw [checkAll, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h, hs⟩ i hi ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (hs i) (fun he ↦ he.symm ▸ h),
      fun h ↦ ⟨h n (by omega), fun i hi ↦ h i (by omega)⟩⟩

/-- Bit r of mask is set when r is an allowed residue modulo p. -/
private def passes (p mask x : ℕ) : Bool := ((mask >>> (x % p)) % 2 == 1)

/-- The kernel checks this condition for each modulus and its mask. -/
private def covers (p mask : ℕ) : Bool :=
  checkAll (fun r ↦ passes p mask (r ^ 5) && passes p mask (p - r ^ 5 % p)) p

private def rootCheck (d : ℕ) : Bool :=
  !checkAll (fun i ↦ i ^ 5 != d) 40

/-- Extend a residue modulo M by the next mixed-radix digit. -/
private def step (M p mask digits : ℕ) (next : ℕ → Bool) (r : ℕ) : Bool :=
  checkAll (fun i ↦
    let t := r + M * i
    !(passes p mask t) || next t) digits

private def guardResidue (p mask : ℕ) (next : ℕ → Bool) (r : ℕ) : Bool :=
  !(passes p mask r) || next r

/-- Find trial roots by integer Newton steps. Only the two final inequalities
matter for correctness, so the algorithm needs no convergence assumption. -/
private def trial (u : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (u.log2 / 5 + 1)
  | j + 1 => let r := trial u j; (4 * r + u / r ^ 4) / 5

private def bracket (n : ℕ) : Bool :=
  let r := trial n.factorial 20
  decide (9 * (r ^ 5) + n ^ 2 < 9 * n.factorial) &&
    decide (9 * n.factorial + n ^ 2 < 9 * (r + 1) ^ 5)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
private lemma checked_brackets : checkAll (fun i ↦ bracket (i + 8)) 243 = true := by
  decide +kernel

private lemma small_gap {n m : ℕ} (hn : 8 ≤ n) (hu : n < 251) :
    (n : ℤ) ^ 2 < 9 * |(n.factorial : ℤ) - (m : ℤ) ^ 5| := by
  have hb := checkAll_iff.mp checked_brackets (n - 8) (by omega)
  rw [Nat.sub_add_cancel hn, bracket] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  let r := trial n.factorial 20
  rcases le_or_gt m r with hm | hm
  · have h : 9 * m ^ 5 + n ^ 2 < 9 * n.factorial := by
      exact lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 5)) _) hb.1
    have h' : 9 * (m : ℤ) ^ 5 + (n : ℤ) ^ 2 < 9 * (n.factorial : ℤ) := by exact_mod_cast h
    linarith [le_abs_self ((n.factorial : ℤ) - (m : ℤ) ^ 5)]
  · have h : 9 * n.factorial + n ^ 2 < 9 * m ^ 5 :=
      lt_of_lt_of_le hb.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 5))
    have h' : 9 * (n.factorial : ℤ) + (n : ℤ) ^ 2 < 9 * (m : ℤ) ^ 5 := by exact_mod_cast h
    linarith [neg_le_abs ((n.factorial : ℤ) - (m : ℤ) ^ 5)]

/-- A prime above n/2 occurs exactly once, ruling out zero difference. -/
private lemma factorial_ne_power {n m k : ℕ} (hn : 8 ≤ n) (hk : 2 ≤ k) :
    n.factorial ≠ m ^ k := by
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hlarge : n < p ^ 2 := by nlinarith [hp.two_le, show n < 2 * p by omega]
  have hf : n.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow (by omega) hlarge)]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  intro he
  rw [he, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
  exact absurd (Nat.eq_one_of_mul_eq_one_right hf) (by omega)

/-- A small difference between n! and a fifth power passes any certified
test whose modulus divides n!. -/
private lemma passes_gap {n m d p mask : ℕ} (hp : 0 < p) (hpn : p ≤ n)
    (hc : covers p mask = true) (hd : n.factorial = m ^ 5 + d ∨ m ^ 5 = n.factorial + d) :
    passes p mask d = true := by
  have hrs := checkAll_iff.mp hc (m % p) (Nat.mod_lt _ hp)
  rw [Bool.and_eq_true] at hrs
  have hn : n.factorial ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_factorial hp hpn)
  have hm : m ^ 5 ≡ (m % p) ^ 5 [MOD p] := Nat.pow_mod _ _ _
  rcases hd with hd | hd
  · have hz : (m % p) ^ 5 % p + d ≡ 0 [MOD p] := by
      rw [hd] at hn
      exact Nat.ModEq.trans ((show (m % p) ^ 5 % p ≡ m ^ 5 [MOD p] by
        rw [Nat.ModEq, Nat.mod_mod]; exact hm.symm).add_right d) hn
    have hq : (m % p) ^ 5 % p + (p - (m % p) ^ 5 % p) ≡ 0 [MOD p] := by
      rw [Nat.add_sub_of_le (Nat.mod_lt _ hp).le]
      exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    have he := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (hz.trans hq.symm)
    unfold passes at *
    rw [show d % p = (p - (m % p) ^ 5 % p) % p from he]
    exact hrs.2
  · have he : d ≡ (m % p) ^ 5 [MOD p] := by
      rw [hd] at hm
      simpa only [zero_add] using (hn.symm.add_right d).trans hm
    unfold passes at *
    rw [show d % p = (m % p) ^ 5 % p from he]
    exact hrs.1

private lemma advance {M p mask digits x : ℕ} {next : ℕ → Bool}
    (hm : 0 < M) (hbound : x % (M * p) < digits * M)
    (hx : passes p mask x = true)
    (hc : step M p mask digits next (x % M) = true) :
    next (x % (M * p)) = true := by
  let t := x % (M * p)
  have he : x % M + M * (t / M) = t := by
    have he' : t % M = x % M := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
    rw [← he', Nat.mod_add_div]
  have ht : passes p mask t = true := by
    unfold passes t
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
    exact hx
  have h := checkAll_iff.mp hc (t / M) ((Nat.div_lt_iff_lt_mul hm).mpr hbound)
  simp only [he, ht, Bool.not_true, Bool.false_or] at h
  exact h

private lemma guard_ok {p mask x : ℕ} {next : ℕ → Bool}
    (hx : passes p mask x = true) (hc : guardResidue p mask next x = true) :
    next x = true := by
  simpa only [guardResidue, hx, Bool.not_true, Bool.false_or] using hc

private lemma rootCheck_sound {d : ℕ} (h : rootCheck d = true) : ∃ a < 40, a ^ 5 = d := by
  by_contra! hn
  have he : checkAll (fun i ↦ i ^ 5 != d) 40 = true :=
    checkAll_iff.mpr fun i hi ↦ bne_iff_ne.mpr (hn i hi)
  simp [rootCheck, he] at h

/-! ### Certified residue masks

Each mask is the sum of 2^r over the distinct fifth-power residues r modulo p.
The proof below verifies all required bits independently via `covers`.
The final digit need only range from 0 to 4 since 5 · 21321025 > 10⁸.
-/

private def lastTest (d : ℕ) := decide (100000000 < d) || rootCheck d

private def sieve13 : ℕ → Bool :=
  guardResidue 251
    3070838972114386228091075521526047481306190190235700064165338002148364977463 lastTest

private def sieve12 : ℕ → Bool :=
  guardResidue 241 2886824755836974112698920959002055420074494729043785157169289940177619223 sieve13

private def sieve11 : ℕ → Bool :=
  guardResidue 211 1646609379155263583475236513550712436066945436715780794061213699 sieve12

private def sieve10 : ℕ → Bool :=
  guardResidue 191 1718119161985984068708272714724281688748916307091982927971 sieve11

private def sieve9 : ℕ → Bool :=
  guardResidue 181 1556470060116154973847123159519763190199979604389265539 sieve10

private def sieve8 : ℕ → Bool :=
  guardResidue 151 2330477215196999814887950329971297982538645783 sieve9

private def sieve7 : ℕ → Bool :=
  guardResidue 131 1361145207472481878536924095327897387011 sieve8

private def sieve6 : ℕ → Bool :=
  guardResidue 101 1309914647515054879075645670467 sieve7

private def sieve5 : ℕ → Bool :=
  step 21321025 71 1180594192085416935427 5 sieve6

private def sieve4 : ℕ → Bool :=
  step 349525 61 1154470721324345347 61 sieve5

private def sieve3 : ℕ → Bool :=
  step 8525 41 1378818736651 41 sieve4

private def sieve2 : ℕ → Bool :=
  step 275 31 1174405219 31 sieve3

private def sieve1 : ℕ → Bool :=
  step 11 25 17039491 25 sieve2

private def sieve0 : ℕ → Bool :=
  step 1 11 1027 11 sieve1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 30000000 in
private lemma sieve_checked : sieve0 0 = true := by decide +kernel

/-- Mixed-radix enumeration up to 10⁸. The first six moduli give a product
larger than 10⁸. Later moduli only filter the remaining candidates. -/
private lemma gap_is_fifth {n m d : ℕ} (hn : 251 ≤ n) (hu : d ≤ 100000000)
    (hd : n.factorial = m ^ 5 + d ∨ m ^ 5 = n.factorial + d) :
    ∃ a < 40, a ^ 5 = d := by
  have h0 : sieve0 (d % 1) = true := by rw [Nat.mod_one]; exact sieve_checked
  have hp0 : passes 11 1027 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve0 at h0
  have h1 := advance (M := 1) (p := 11) (digits := 11) (next := sieve1)
    (by decide) (Nat.mod_lt d (by decide : 0 < 11)) hp0 h0
  rw [show 1 * 11 = 11 by rfl] at h1
  have hp1 : passes 25 17039491 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve1 at h1
  have h2 := advance (M := 11) (p := 25) (digits := 25) (next := sieve2)
    (by decide) (Nat.mod_lt d (by decide : 0 < 275)) hp1 h1
  rw [show 11 * 25 = 275 by rfl] at h2
  have hp2 : passes 31 1174405219 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve2 at h2
  have h3 := advance (M := 275) (p := 31) (digits := 31) (next := sieve3)
    (by decide) (Nat.mod_lt d (by decide : 0 < 8525)) hp2 h2
  rw [show 275 * 31 = 8525 by rfl] at h3
  have hp3 : passes 41 1378818736651 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve3 at h3
  have h4 := advance (M := 8525) (p := 41) (digits := 41) (next := sieve4)
    (by decide) (Nat.mod_lt d (by decide : 0 < 349525)) hp3 h3
  rw [show 8525 * 41 = 349525 by rfl] at h4
  have hp4 : passes 61 1154470721324345347 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve4 at h4
  have h5 := advance (M := 349525) (p := 61) (digits := 61) (next := sieve5)
    (by decide) (Nat.mod_lt d (by decide : 0 < 21321025)) hp4 h4
  rw [show 349525 * 61 = 21321025 by rfl] at h5
  have hp5 : passes 71 1180594192085416935427 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve5 at h5
  have h6 := advance (M := 21321025) (p := 71) (digits := 5) (next := sieve6)
    (by decide) (by omega) hp5 h5
  rw [Nat.mod_eq_of_lt (by omega : d < 21321025 * 71)] at h6
  have hp6 : passes 101 1309914647515054879075645670467 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve6 at h6
  have h7 := guard_ok (next := sieve7) hp6 h6
  have hp7 : passes 131 1361145207472481878536924095327897387011 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve7 at h7
  have h8 := guard_ok (next := sieve8) hp7 h7
  have hp8 : passes 151 2330477215196999814887950329971297982538645783 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve8 at h8
  have h9 := guard_ok (next := sieve9) hp8 h8
  have hp9 : passes 181 1556470060116154973847123159519763190199979604389265539 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve9 at h9
  have h10 := guard_ok (next := sieve10) hp9 h9
  have hp10 : passes 191 1718119161985984068708272714724281688748916307091982927971 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve10 at h10
  have h11 := guard_ok (next := sieve11) hp10 h10
  have hp11 : passes 211
      1646609379155263583475236513550712436066945436715780794061213699 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve11 at h11
  have h12 := guard_ok (next := sieve12) hp11 h11
  have hp12 : passes 241
      2886824755836974112698920959002055420074494729043785157169289940177619223 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve12 at h12
  have h13 := guard_ok (next := sieve13) hp12 h12
  have hp13 : passes 251
      3070838972114386228091075521526047481306190190235700064165338002148364977463 d = true :=
    passes_gap (by decide) (by omega) (by decide +kernel) hd
  unfold sieve13 at h13
  have h14 := guard_ok (next := lastTest) hp13 h13
  apply rootCheck_sound
  simpa only [lastTest, decide_eq_false (not_lt.mpr hu), Bool.false_or] using h14

/-! ## A large divisor of the factorial -/

/-- Powers of a divisor of c! are obtained by grouping into blocks of length c. -/
private lemma block_dvd {a c n e : ℕ} (ha : a ∣ c.factorial) (he : c * e ≤ n) :
    a ^ e ∣ n.factorial := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial he)
  clear he
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_dvd_mul ih ha).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- This is the part of 100! supported at primes not congruent to 0 or 1 mod 5. -/
private def block : ℕ :=
  2 ^ 97 * 3 ^ 48 * 7 ^ 16 * 13 ^ 7 * 17 ^ 5 * 19 ^ 5 * 23 ^ 4 * 29 ^ 3 *
  37 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 * 59 * 67 * 73 * 79 * 83 * 89 * 97

private lemma block_size : 2 ^ 400 ≤ block := by decide +kernel

private lemma block_factorial : block ∣ Nat.factorial 100 := by decide +kernel

/-- The product of the fifth and tenth cyclotomic polynomials. -/
private def both (b : ℕ) := b ^ 8 + b ^ 6 + b ^ 4 + b ^ 2 + 1

private lemma coprime_test (p b : ℕ) (hp : 0 < p)
    (h : checkAll (fun r ↦ p.gcd (both r) == 1) p = true) :
    p.Coprime (both b) := by
  have h' := beq_iff_eq.mp (checkAll_iff.mp h (b % p) (Nat.mod_lt _ hp))
  have he : b % p ≡ b [MOD p] := Nat.mod_mod _ _
  have he' : both (b % p) ≡ both b [MOD p] :=
    ((((he.pow 8).add (he.pow 6)).add (he.pow 4)).add (he.pow 2)).add_right 1
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  rw [Nat.gcd_rec] at h'
  rw [← show both (b % p) % p = both b % p from he']
  exact h'

/-- Each prime of the block is coprime to both cyclotomic factors.
The residue checks use only moduli at most 97. -/
private lemma block_coprime (b : ℕ) : block.Coprime (both b) := by
  unfold block
  repeat' first
    | apply Nat.coprime_mul_iff_left.mpr; constructor
    | apply Nat.Coprime.pow_left
    | exact coprime_test _ _ (by decide) (by decide +kernel)

private lemma factor_gap {n a b : ℕ} (hb : 0 < b)
    (hd : n.factorial = (a * b) ^ 5 + a ^ 5 ∨ (a * b) ^ 5 = n.factorial + a ^ 5) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ b + 1 ∧ y ∣ both b ∧ n.factorial = a ^ 5 * x * y := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b from hb)
  let P := b ^ 4 + b ^ 3 + b ^ 2 + b + 1
  let Q := t ^ 4 + 3 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1
  have he : both b = P * Q := by unfold both P Q; rw [ht]; ring
  rcases hd with hd | hd
  · refine ⟨b + 1, Q, by omega, le_rfl, ⟨P, by rw [he, mul_comm]⟩, ?_⟩
    rw [hd, ht]
    unfold Q
    ring
  · have ht0 : 0 < t := by
      by_contra! h
      rw [ht, show t = 0 by omega, add_zero, mul_one] at hd
      have := Nat.factorial_pos n
      omega
    refine ⟨t, P, ht0, by omega, ⟨Q, he⟩, ?_⟩
    apply Nat.add_right_cancel (m := a ^ 5)
    rw [← hd]
    unfold P
    rw [ht]
    ring

private lemma root_bound {n m a j : ℕ} (hn : 251 ≤ n) (hj : 2 ≤ j)
    (hnj : n ≤ 2 ^ (5 * j)) (ha : a ^ 5 ≤ 100000000)
    (hm : m ^ 5 ≤ n.factorial + a ^ 5) : m ≤ 2 ^ (j * n + 1) := by
  have hf : n.factorial ≤ 2 ^ (5 * j * n) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hnj _)
  have hd : a ^ 5 ≤ 2 ^ (5 * j * n) := by
    refine ha.trans ((show 100000000 ≤ 2 ^ 27 by decide).trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : (5 : ℕ) ≠ 0)).mp
  rw [← pow_mul, show (j * n + 1) * 5 = 5 * j * n + 5 by ring, pow_add]
  omega

private lemma large_block {n m a : ℕ} (hn : 251 ≤ n) (hu : n ≤ 30000)
    (ha : a ^ 5 ≤ 100000000) (hm : m ^ 5 ≤ n.factorial + a ^ 5) :
    a ^ 5 * (m + 1) < block ^ (n / 100) := by
  have hchoice : ∃ j : ℕ, 2 ≤ j ∧ n ≤ 2 ^ (5 * j) ∧
      27 + (j * n + 2) < 400 * (n / 100) := by
    by_cases h : n ≤ 512
    · exact ⟨2, le_rfl, by norm_num; omega, by omega⟩
    · exact ⟨3, by decide, by norm_num; omega, by omega⟩
  obtain ⟨j, hj, hnj, he⟩ := hchoice
  have hb := root_bound hn hj hnj ha hm
  have hm1 : m + 1 ≤ 2 ^ (j * n + 2) := by
    rw [show j * n + 2 = j * n + 1 + 1 from rfl, pow_succ]
    have : 0 < 2 ^ (j * n + 1) := by positivity
    omega
  calc
    _ ≤ 2 ^ 27 * 2 ^ (j * n + 2) :=
      Nat.mul_le_mul (ha.trans (by decide)) hm1
    _ = 2 ^ (27 + (j * n + 2)) := (pow_add _ _ _).symm
    _ < 2 ^ (400 * (n / 100)) := Nat.pow_lt_pow_right (by decide) he
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left block_size _

/-- The fixed divisor of n! must divide the small factor a⁵(b ± 1). -/
private lemma fifth_gap_impossible {n m a : ℕ} (hn : 251 ≤ n) (hu : n ≤ 30000)
    (hm : 0 < m) (ha : a < 40) (ha' : a ^ 5 ≤ 100000000)
    (hd : n.factorial = m ^ 5 + a ^ 5 ∨ m ^ 5 = n.factorial + a ^ 5) : False := by
  have ha0 : 0 < a := by
    by_contra! h
    have hne := factorial_ne_power (m := m) (by omega : 8 ≤ n) (by decide : 2 ≤ 5)
    rw [show a = 0 by omega, zero_pow (by decide : (5 : ℕ) ≠ 0), add_zero, add_zero] at hd
    exact hne (hd.elim id Eq.symm)
  have hdiv : a ^ 5 ∣ n.factorial := block_dvd (Nat.dvd_factorial ha0 le_rfl) (by omega)
  have ham : a ∣ m := by
    apply (Nat.pow_dvd_pow_iff (by decide : (5 : ℕ) ≠ 0)).mp
    rcases hd with h | h
    · rw [h] at hdiv
      exact (Nat.dvd_add_left dvd_rfl).mp hdiv
    · rw [h]
      exact dvd_add hdiv dvd_rfl
  have hbound := large_block hn hu ha' (show m ^ 5 ≤ n.factorial + a ^ 5 by omega)
  obtain ⟨b, rfl⟩ := ham
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hm)
  obtain ⟨x, y, hx, hx', hy, he⟩ := factor_gap hb hd
  have hB : block ^ (n / 100) ∣ n.factorial :=
    block_dvd block_factorial (Nat.mul_div_le _ _)
  rw [he] at hB
  have hc := (block_coprime b).pow_left (n / 100)
  have hs := (hc.of_dvd_right hy).dvd_of_dvd_mul_right hB
  have hle := Nat.le_of_dvd (show 0 < a ^ 5 * x by positivity) hs
  have hxb : x ≤ a * b + 1 := hx'.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ ha0) _)
  exact (not_le.mpr hbound) (hle.trans (Nat.mul_le_mul_left _ hxb))

private lemma fifth_bound {n m : ℕ} (hn : 8 ≤ n) (hu : n ≤ 30000) (hm : 0 < m) :
    (n : ℤ) ^ 2 < 9 * |(n.factorial : ℤ) - (m : ℤ) ^ 5| := by
  by_cases h : n < 251
  · exact small_gap hn h
  have h251 : 251 ≤ n := by omega
  by_contra! hs
  let d := ((n.factorial : ℤ) - (m : ℤ) ^ 5).natAbs
  have hgap : (d : ℤ) = |(n.factorial : ℤ) - (m : ℤ) ^ 5| := Int.natCast_natAbs _
  have hd : n.factorial = m ^ 5 + d ∨ m ^ 5 = n.factorial + d := by
    have hnz : 0 ≤ (d : ℤ) := by positivity
    have he := (abs_eq hnz).mp hgap.symm
    have hm' : ((m ^ 5 : ℕ) : ℤ) = (m : ℤ) ^ 5 := by push_cast; rfl
    omega
  have hdmax : d ≤ 100000000 := by
    rw [← hgap] at hs
    have hmax : (n : ℤ) ^ 2 ≤ (30000 : ℤ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) 2
    omega
  obtain ⟨a, ha, he⟩ := gap_is_fifth h251 hdmax hd
  rw [← he] at hdmax hd
  exact fifth_gap_impossible h251 hu hm ha hdmax hd

/-- A quadratic strengthening of factorial separation for multiples of five. -/
theorem quadratic_gap_five_dvd (n m k : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 30000)
    (hm : 2 ≤ m) (hk : 2 ≤ k) (h5 : 5 ∣ k) :
    (n : ℤ) ^ 2 < 9 * |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  obtain ⟨j, rfl⟩ := h5
  have hj : 0 < j := by omega
  have hbase : 2 ≤ m ^ j := hm.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < m) hj)
  rw [Nat.mul_comm 5 j, pow_mul]
  simpa only [Nat.cast_pow] using fifth_bound hn hn' (by omega : 0 < m ^ j)
/-! ## An infinite family

For a 256th power, a small nonzero gap can be reduced to 1 or a large prime
after removing common powers. Quadratic reciprocity excludes the prime case.
In the remaining case the factor b^128 + 1 is too large for the part of n!
supported on 2 and primes ≡ 1 (mod 256).
-/

section Infinite

open Finset

/-- The terms of an arithmetic progression of difference 256. -/
private def progression (s : ℕ) := ∏ i ∈ range s, (256 * (i + 1) + 1)

/-- Apart from powers of 2, the product contains s!. Work modulo each prime
power dividing s!, where the step 256 is invertible for odd primes. -/
private lemma progression_dvd (s : ℕ) : s.factorial ∣ 2 ^ s * progression s := by
  have hpos : 0 < progression s := prod_pos (fun _ _ ↦ by omega)
  apply (Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero _) (by positivity)).mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization (by positivity)).mp
  by_cases hp2 : p = 2
  · subst p
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by
      simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two s)) _
  refine dvd_mul_of_dvd_right ?_ _
  let e := s.factorial.factorization p
  by_cases he : e = 0
  · change p ^ e ∣ _
    simp [he]
  have hpow : 1 < p ^ e := one_lt_pow₀ hp.one_lt he
  have hc : Nat.Coprime 256 (p ^ e) := by
    have h2 : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).symm
    exact (h2.pow_left 8).pow_right e
  obtain ⟨t, _, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hpow
  have hinv : 1 ≡ 256 * t [MOD p ^ e] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hpow, ht]
  have hprog : progression s ≡ 256 ^ s * (t + 1).ascFactorial s [MOD p ^ e] := by
    rw [Nat.ascFactorial_eq_prod_range, ← Finset.card_range s, ← Finset.prod_const,
      Finset.card_range, ← Finset.prod_mul_distrib]
    apply Nat.ModEq.prod
    intro i _
    rw [show 256 * (t + 1 + i) = 256 * (i + 1) + 256 * t by ring]
    exact hinv.add_left _
  have hpf : p ^ e ∣ s.factorial :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr le_rfl
  have hdiv : p ^ e ∣ 256 ^ s * (t + 1).ascFactorial s :=
    dvd_mul_of_dvd_right (hpf.trans (Nat.factorial_dvd_ascFactorial _ _)) _
  exact Nat.modEq_zero_iff_dvd.mp (hprog.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))

/-- A small common multiple of the primes up to n that are 1 modulo 256. -/
private lemma sparse_primes (n : ℕ) :
    ∃ u : ℕ, 0 < u ∧ u ^ 16 ≤ 2 ^ n ∧
      ∀ p : ℕ, p.Prime → p ≤ n → (∃ j, p = j * 256 + 1) → p ∣ u := by
  let s := n / 256
  obtain ⟨v, hv⟩ := progression_dvd s
  have hpos : 0 < progression s := prod_pos (fun _ _ ↦ by omega)
  have hv0 : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega, mul_zero] at hv
    exact (by positivity : 0 < 2 ^ s * progression s).ne' hv
  have hub : progression s ≤ 512 ^ s * s.factorial := by
    calc
      _ ≤ ∏ i ∈ range s, 512 * (i + 1) := by
        apply Finset.prod_le_prod (fun i _ ↦ ?_)
        omega
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range, prod_range_add_one_eq_factorial]
  have hvb : v ≤ 2 ^ (10 * s) := by
    apply le_of_mul_le_mul_left _ (Nat.factorial_pos s)
    rw [← hv]
    calc
      _ ≤ 2 ^ s * (512 ^ s * s.factorial) := Nat.mul_le_mul_left _ hub
      _ = _ := by
        rw [← mul_assoc, ← mul_pow, pow_mul, show 2 * 512 = 2 ^ 10 by norm_num, mul_comm]
  refine ⟨primorial s * v, Nat.mul_pos (primorial_pos _) hv0, ?_, ?_⟩
  · calc
      _ ≤ (4 ^ s * 2 ^ (10 * s)) ^ 16 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (primorial_le_four_pow s) hvb) _
      _ = 2 ^ ((2 * s + 10 * s) * 16) := by
        rw [pow_mul 2 (2 * s + 10 * s), pow_add, pow_mul 2 2, show (2 : ℕ) ^ 2 = 4 from rfl]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold s; omega)
  · rintro p hp hpn ⟨j, hj⟩
    by_cases hps : p ≤ s
    · exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr hps) _
    have hj0 : 1 ≤ j := by have := hp.two_le; omega
    have hjs : j ≤ s := by unfold s; omega
    have hpa : p ∣ progression s := by
      have hm : j - 1 ∈ range s := mem_range.mpr (by omega)
      have hi := dvd_prod_of_mem (fun i ↦ 256 * (i + 1) + 1) hm
      rwa [show 256 * (j - 1 + 1) + 1 = p by omega] at hi
    have hpd : p ∣ s.factorial * v := hv ▸ dvd_mul_of_dvd_right hpa _
    exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp hpd).resolve_left (mt hp.dvd_factorial.mp hps)) _

/-- Squaring the preceding common multiple at each halving restores
the multiplicities floor(n/p) at a cost of one factor 2^n per level. -/
private lemma sparse_powers (j n : ℕ) (hn : n < 2 ^ j) :
    ∃ t : ℕ, 0 < t ∧ t ^ 16 ≤ 2 ^ (j * n) ∧
      ∀ p : ℕ, p.Prime → (∃ k, p = k * 256 + 1) → p ^ (n / p) ∣ t := by
  induction j generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; exact hn
    exact ⟨1, by simp [hn0]⟩
  | succ j ih =>
    rw [pow_succ] at hn
    obtain ⟨t, ht, htb, htdiv⟩ := ih (n / 2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hn)
    obtain ⟨u, hu, hub, hudiv⟩ := sparse_primes n
    refine ⟨u * t ^ 2, by positivity, ?_, ?_⟩
    · calc
        _ = u ^ 16 * (t ^ 16) ^ 2 := by ring
        _ ≤ 2 ^ n * (2 ^ (j * (n / 2))) ^ 2 :=
          Nat.mul_le_mul hub (Nat.pow_le_pow_left htb _)
        _ ≤ 2 ^ (j.succ * n) := by
          rw [← pow_mul, ← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          nlinarith [Nat.mul_le_mul_left j (Nat.div_mul_le_self n 2)]
    · intro p hp hform
      by_cases hpn : p ≤ n
      · have hle : n / p ≤ 1 + n / 2 / p * 2 := by
          rw [Nat.div_div_eq_div_mul, mul_comm 2 p, ← Nat.div_div_eq_div_mul]
          omega
        refine (pow_dvd_pow _ hle).trans ?_
        rw [pow_add, pow_one, pow_mul]
        exact Nat.mul_dvd_mul (hudiv p hp hpn hform) (pow_dvd_pow_of_dvd (htdiv p hp hform) 2)
      · simp [Nat.div_eq_of_lt (not_le.mp hpn)]

private lemma pow_mod_eight (x : ℕ) : x ^ 256 % 8 = 0 ∨ x ^ 256 % 8 = 1 := by
  rw [Nat.pow_mod]
  have hs : x % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize x % 8 = y at *
  interval_cases y <;> decide +kernel

private lemma four_not_dvd (x : ℕ) : ¬4 ∣ x ^ 128 + 1 := by
  have h : x ^ 128 % 4 = 0 ∨ x ^ 128 % 4 = 1 := by
    rw [Nat.pow_mod]
    have hs : x % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize x % 4 = y at *
    interval_cases y <;> decide +kernel
  omega

private lemma val_factorial_le_twice {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) :
    n.factorial.factorization p ≤ 2 * (n / p) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn : 0 < n / p := Nat.div_pos hpn hp.pos
  refine (Nat.factorization_factorial_le_div_pred hp n).trans ?_
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p - 1)).mpr
  have h := Nat.lt_div_mul_add (a := n) hp.pos
  have he : p - 1 + 1 = p := by omega
  nlinarith [Nat.mul_le_mul_right (n / p) hp3, congrArg (fun x ↦ n / p * x) he]

/-- Every odd prime factor of b^128 + 1 is 1 mod 256, and the factor 2
occurs at most once. Thus two copies of the common multiple suffice. -/
private lemma sparse_factor {n b t : ℕ} (hy : b ^ 128 + 1 ∣ n.factorial)
    (ht : 0 < t)
    (hdiv : ∀ p : ℕ, p.Prime → (∃ k, p = k * 256 + 1) → p ^ (n / p) ∣ t) :
    b ^ 128 + 1 ∣ 2 * t ^ 2 := by
  have hy0 : b ^ 128 + 1 ≠ 0 := by positivity
  apply (Nat.factorization_prime_le_iff_dvd hy0 (by positivity)).mp
  intro p hp
  by_cases hpy : p ∣ b ^ 128 + 1
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hpy]; exact Nat.zero_le _
  by_cases hp2 : p = 2
  · subst p
    have hs : (b ^ 128 + 1).factorization 2 < 2 := by
      apply lt_of_not_ge
      exact fun h ↦ four_not_dvd b ((hp.pow_dvd_iff_le_factorization hy0).mpr h)
    exact le_trans (Nat.le_of_lt_succ hs)
      (hp.factorization_pos_of_dvd (by positivity) (dvd_mul_right _ _))
  have hform : ∃ k, p = k * 256 + 1 :=
    Nat.pow_pow_add_primeFactors_one_lt (n := 7) (a := b) hp hp2 hpy
  have hpn := hp.dvd_factorial.mp (hpy.trans hy)
  have hf := (Nat.factorization_le_iff_dvd hy0 (Nat.factorial_ne_zero n)).mpr hy p
  refine hf.trans ((val_factorial_le_twice hp hp2 hpn).trans ?_)
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity : t ^ 2 ≠ 0),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact le_trans (Nat.mul_le_mul_left 2
    ((hp.pow_dvd_iff_le_factorization ht.ne').mp (hdiv p hp hform))) (Nat.le_add_left _ _)

/-- An elementary factorial lower bound overwhelms the sparse part. -/
private lemma factorial_dominates {n j : ℕ} (hn : 32 ≤ n) (hj : 5 ≤ j)
    (hlo : 2 ^ j ≤ n) (hhi : n < 2 ^ (j + 1)) :
    (n ^ 2 * 4) ^ 4 * 2 ^ ((j + 1) * n) < n.factorial ^ 4 := by
  have hbase : 2 ^ (j - 1) ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact hlo
  have hfact : 2 ^ ((j - 1) * (n - n / 2)) ≤ n.factorial := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left hbase _).trans ?_
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
      (Nat.factorial_mul_pow_sub_le_factorial (Nat.div_le_self _ _))
  have he : ((j + 1) * 2 + 2) * 4 + (j + 1) * n <
      (j - 1) * (n - n / 2) * 4 := by
    have h1 := Nat.mul_le_mul_left (j - 1) (show n ≤ 2 * (n - n / 2) by omega)
    have h2 := congrArg (fun x ↦ n * x) (show j - 1 + 1 = j by omega)
    have h3 := Nat.mul_le_mul_left (n - 8) (show 5 ≤ j from hj)
    have h4 := congrArg (fun x ↦ x * j) (show n - 8 + 8 = n by omega)
    nlinarith
  calc
    _ ≤ ((2 ^ (j + 1)) ^ 2 * 2 ^ 2) ^ 4 * 2 ^ ((j + 1) * n) := by gcongr; decide
    _ = 2 ^ (((j + 1) * 2 + 2) * 4 + (j + 1) * n) := by
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    _ < 2 ^ ((j - 1) * (n - n / 2) * 4) := Nat.pow_lt_pow_right (by decide) he
    _ ≤ _ := by rw [pow_mul _ _ 4]; exact Nat.pow_le_pow_left hfact _

private lemma no_unit_gap {n a F b : ℕ} (hn : 32 ≤ n) (ha : a ^ 256 ≤ n ^ 2)
    (hf : n.factorial = a ^ 256 * F) (hd : b ^ 256 = F + 1) : False := by
  let j := Nat.log 2 n
  have hj : 5 ≤ j := Nat.log_mono_right (b := 2) hn
  have hlo : 2 ^ j ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhi : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨t, ht, htb, htd⟩ := sparse_powers (j + 1) n hhi
  let y := b ^ 128 + 1
  have hsq : (b ^ 128) ^ 2 = F + 1 := by rw [← pow_mul]; exact hd
  have hy : y ∣ F := by
    rw [← Nat.add_sub_cancel F 1, ← hsq]
    have hb : 1 ≤ b ^ 128 := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hsq)
    refine ⟨b ^ 128 - 1, ?_⟩
    unfold y
    generalize b ^ 128 = x at *
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [Nat.add_sub_cancel_left, show (1 + r) ^ 2 = (1 + r + 1) * r + 1 by ring,
      Nat.add_sub_cancel]
  have hyn : y ∣ n.factorial := hf ▸ dvd_mul_of_dvd_right hy _
  have hyt : y ≤ 2 * t ^ 2 := Nat.le_of_dvd (by positivity) (sparse_factor hyn ht htd)
  have hF : F ≤ 4 * t ^ 4 := by
    calc
      _ ≤ (b ^ 128) ^ 2 := by rw [hsq]; omega
      _ ≤ (2 * t ^ 2) ^ 2 := Nat.pow_le_pow_left (le_trans (Nat.le_succ _) hyt) _
      _ = 4 * t ^ 4 := by rw [mul_pow, ← pow_mul]; rfl
  have hm : n.factorial ≤ n ^ 2 * 4 * t ^ 4 := by
    rw [hf, mul_assoc]
    exact Nat.mul_le_mul ha hF
  apply (not_le.mpr (factorial_dominates hn hj hlo hhi))
  refine (Nat.pow_le_pow_left hm 4).trans ?_
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left _ htb

/-! ### Eliminating a prime difference by quadratic reciprocity -/

/-- Elementary descent for the least nonsquare. If x exceeds the cutoff, write
x v = p + w with v = ceil(p/x) and both v and w smaller than x. -/
private lemma small_nonsquare {p L : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hsize : 9 * p ≤ L ^ 2)
    (hs : ∀ q : ℕ, q.Prime → q ≤ L → IsSquare (q : ZMod p)) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsmall (x : ℕ) : x ≤ L → IsSquare (x : ZMod p) := by
    induction x using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime q hq => exact hs q hq
    | mul a b ia ib =>
      intro h
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      rw [Nat.cast_mul]
      exact (ia ((Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans h)).mul
        (ib ((Nat.le_mul_of_pos_left _ (by omega : 0 < a)).trans h))
  have hall (x : ℕ) (hx : x < p) : IsSquare (x : ZMod p) := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hxl : x ≤ L
      · exact hsmall x hxl
      have hx0 : 0 < x := by omega
      let v := (p - 1) / x + 1
      let w := x * v - p
      have hv : v < x := by
        have h1 : L < x := by omega
        have h2 : p - 1 < L * x := by
          nlinarith [hp.pos, Nat.sub_le p 1, Nat.mul_le_mul_left L h1.le]
        have h3 := (Nat.div_lt_iff_lt_mul hx0).mpr h2
        unfold v
        omega
      have he : p ≤ x * v := by
        have h := Nat.lt_div_mul_add (a := p - 1) hx0
        unfold v
        rw [mul_add, mul_one, mul_comm x]
        omega
      have hw : w < x := by
        unfold w v
        rw [mul_add, mul_one]
        have h := Nat.mul_div_le (p - 1) x
        omega
      have hve : (v : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h ↦ (hv.trans hx).not_ge (Nat.le_of_dvd (Nat.succ_pos _) h)
      have heq : (w : ZMod p) = x * (v : ZMod p) := by
        simp only [w, Nat.cast_sub he, Nat.cast_mul, ZMod.natCast_self, sub_zero]
      have sq := (ih w hw (hw.trans hx)).div (ih v hv (hv.trans hx))
      rwa [heq, mul_div_cancel_right₀ _ hve] at sq
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; exact hp2)
  exact ha (by simpa only [ZMod.natCast_zmod_val] using hall a.val a.val_lt)

/-- When p is 3 mod 4, the square of interest on the other side of
reciprocity is -p, including the case q ≡ 3 mod 4. -/
private lemma negative_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p % 4 = 3) (hq : q ≠ 2) (hs : IsSquare (-(p : ZMod q))) :
    IsSquare (q : ZMod p) := by
  by_cases he : p = q
  · subst q
    rw [ZMod.natCast_self]
    exact IsSquare.zero
  have hpq : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ he ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hd).symm
  have hodd := (Nat.Prime.eq_two_or_odd (show q.Prime from Fact.out)).resolve_left hq
  by_cases hq3 : q % 4 = 3
  · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp hq3 he).mpr
    intro h
    have hneg := hs.div h
    rw [neg_div, div_self hpq] at hneg
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hneg) hq3
  · have hq1 : q % 4 = 1 := by omega
    have hm := (ZMod.exists_sq_eq_neg_one_iff.mpr hq3).mul hs
    rw [neg_mul_neg, one_mul] at hm
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 (by omega : p ≠ 2)).mp hm

private lemma no_prime_gap {p L F b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hl : 8 ≤ L) (hsize : 9 * p ≤ L ^ 2) (hF : L.factorial ∣ F)
    (hd : F = b ^ 256 + p ∨ b ^ 256 = F + p) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h8 : 8 ∣ F := (Nat.dvd_factorial (by decide) hl).trans hF
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have hmod := pow_mod_eight b
  apply small_nonsquare hp hp2 hsize
  intro q hq hql
  by_cases he : q = 2
  · subst q
    rw [Nat.cast_ofNat]
    exact (ZMod.exists_sq_eq_two_iff hp2).mpr (by omega)
  let _ : Fact q.Prime := ⟨hq⟩
  have hf : (F : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.dvd_factorial hq.pos hql).trans hF)
  have hs : IsSquare ((b : ZMod q) ^ 256) :=
    ⟨(b : ZMod q) ^ 128, by rw [← pow_add]⟩
  rcases hd with hd | hd
  · rw [hd, Nat.cast_add, Nat.cast_pow] at hf
    rw [eq_neg_of_add_eq_zero_left hf] at hs
    exact negative_reciprocity (by omega : p % 4 = 3) he hs
  · have heq := congrArg (fun x : ℕ ↦ (x : ZMod q)) hd
    simp only [Nat.cast_pow, Nat.cast_add, hf, zero_add] at heq
    rw [heq] at hs
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p % 4 = 1) he).mpr hs

/-! ### Removing common powers -/

/-- With e = floor(L/q) ≥ 3 one has q^e > L²/9, even for q = 2. -/
private lemma enough_factors {q L : ℕ} (hq : 2 ≤ q) (hL : 3 * q ≤ L) :
    L ^ 2 < 9 * q ^ (L / q) := by
  have hq0 : 0 < q := by omega
  have aux (e : ℕ) (he : 3 ≤ e) : ((e + 1) * q) ^ 2 ≤ 9 * q ^ e := by
    induction e, he using Nat.le_induction with
    | base =>
      rw [mul_pow, pow_succ q 2]
      nlinarith [Nat.mul_le_mul_right (q ^ 2) hq]
    | succ e he ih =>
      calc
        _ ≤ ((e + 1) * q) ^ 2 * 2 := by
          rw [mul_pow, mul_pow, mul_right_comm (_ ^ 2) (q ^ 2)]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ 9 * q ^ e * q := Nat.mul_le_mul ih hq
        _ = _ := by rw [pow_succ q e, mul_assoc]
  have hl : L < (L / q + 1) * q := by
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add hq0
  exact (Nat.pow_lt_pow_left hl (by decide : (2 : ℕ) ≠ 0)).trans_le
    (aux _ ((Nat.le_div_iff_mul_le hq0).mpr hL))

private lemma normalize_gap {n m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hgap : n.factorial = m ^ 256 + d ∨ m ^ 256 = n.factorial + d) :
    ∃ a b F r : ℕ, 0 < a ∧ 0 < r ∧ n.factorial = a ^ 256 * F ∧ d = a ^ 256 * r ∧
      (F = b ^ 256 + r ∨ b ^ 256 = F + r) ∧
      ∀ q : ℕ, 2 ≤ q → q ∣ b → ¬ q ^ 256 ∣ F := by
  let P (a : ℕ) := a ∣ m ∧ a ^ 256 ∣ n.factorial
  classical
  let a := Nat.findGreatest P m
  have h1 : P 1 := by simp [P]
  have ha : P a := Nat.findGreatest_spec hm h1
  have ha0 : 0 < a := Nat.le_findGreatest hm h1
  have ha1 := ha.1
  have ha2 := ha.2
  have had : a ^ 256 ∣ d := by
    have ham := pow_dvd_pow_of_dvd ha1 256
    rcases hgap with he | he
    · rw [he] at ha2
      exact (Nat.dvd_add_right ham).mp ha2
    · rw [he] at ham
      exact (Nat.dvd_add_right ha2).mp ham
  obtain ⟨b, hb⟩ := ha1
  obtain ⟨F, hF⟩ := ha2
  obtain ⟨r, hr⟩ := had
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h ↦ by simp [h, hr] at hd)
  refine ⟨a, b, F, r, ha0, hr0, hF, hr, ?_, ?_⟩
  · have hpos : 0 < a ^ 256 := by positivity
    rw [hF, hb, hr, mul_pow, ← mul_add, ← mul_add] at hgap
    exact hgap.imp (Nat.mul_left_cancel hpos) (Nat.mul_left_cancel hpos)
  · intro q hq hqb hqF
    have hqm : a * q ∣ m := hb ▸ Nat.mul_dvd_mul_left a hqb
    have hP : P (a * q) := by
      refine ⟨hqm, ?_⟩
      rw [mul_pow, hF]
      exact Nat.mul_dvd_mul_left _ hqF
    have hle : a * q ≤ a := Nat.le_findGreatest (Nat.le_of_dvd hm hqm) hP
    nlinarith

/-- After removing a^256, a sufficiently long factorial still divides the
quotient. For a ≥ 2 the factorial of floor(n/2) suffices for the reduced gap. -/
private lemma reduced_range {n a F r : ℕ} (hn : 32 ≤ n) (ha : 0 < a) (hr : 0 < r)
    (hf : n.factorial = a ^ 256 * F) (hsize : 9 * (a ^ 256 * r) ≤ n ^ 2) :
    ∃ L : ℕ, 8 ≤ L ∧ L.factorial ∣ F ∧ 9 * r ≤ L ^ 2 := by
  by_cases ha1 : a = 1
  · subst a
    simp only [one_pow, one_mul] at hf hsize
    exact ⟨n, by omega, dvd_of_eq hf, hsize⟩
  have ha2 : 2 ≤ a := by omega
  have hpow : 512 * a ≤ a ^ 128 := by
    rw [show (512 : ℕ) = 2 ^ 9 by decide, pow_succ a 127]
    exact Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left ha2 9).trans (Nat.pow_le_pow_right ha (by decide)))
  have han : a ^ 128 ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul, show 128 * 2 = 256 by decide]
    have hle := Nat.le_mul_of_pos_right (a ^ 256) hr
    omega
  have hhalf : a ^ 256 ∣ (n / 2).factorial :=
    block_dvd (Nat.dvd_factorial ha le_rfl) (by omega)
  refine ⟨n / 2, by omega, ?_, ?_⟩
  · apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos ha : 0 < a ^ 256)
    rw [← hf]
    exact (Nat.mul_dvd_mul hhalf dvd_rfl).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
        (Nat.factorial_dvd_factorial (by omega)))
  · have h9 : 9 ≤ a ^ 256 :=
      (show 9 ≤ 2 ^ 4 by decide).trans ((Nat.pow_le_pow_left ha2 4).trans
        (Nat.pow_le_pow_right ha (by decide)))
    have hn' : n ≤ 3 * (n / 2) := by omega
    have h1 := Nat.pow_le_pow_left hn' 2
    have h2 := Nat.mul_le_mul_right r h9
    nlinarith

private lemma residual_one {L F r b : ℕ} (hL : 8 ≤ L) (hF : L.factorial ∣ F)
    (hr : 0 < r) (hsize : 9 * r ≤ L ^ 2)
    (hd : F = b ^ 256 + r ∨ b ^ 256 = F + r)
    (hmax : ∀ q : ℕ, 2 ≤ q → q ∣ b → ¬ q ^ 256 ∣ F) : r = 1 := by
  have hlarge (q : ℕ) (hq : q.Prime) (hqr : q ∣ r) : L < 3 * q := by
    by_contra! hqL
    have hqF : q ^ (L / q) ∣ F :=
      (block_dvd (Nat.dvd_factorial hq.pos le_rfl) (Nat.mul_div_le L q)).trans hF
    have hqF' : q ∣ F := (Nat.dvd_factorial hq.pos (by omega : q ≤ L)).trans hF
    have hqb : q ∣ b := by
      apply hq.dvd_of_dvd_pow (n := 256)
      rcases hd with h | h
      · rw [h] at hqF'
        exact (Nat.dvd_add_left hqr).mp hqF'
      · rw [h]
        exact dvd_add hqF' hqr
    have hlt : L / q < 256 := by
      exact lt_of_not_ge fun h ↦ hmax q hq.two_le hqb ((pow_dvd_pow q h).trans hqF)
    have hpow : q ^ (L / q) ∣ b ^ 256 :=
      (pow_dvd_pow_of_dvd hqb _).trans (pow_dvd_pow _ hlt.le)
    have hdiv : q ^ (L / q) ∣ r := by
      rcases hd with h | h
      · rw [h] at hqF
        exact (Nat.dvd_add_right hpow).mp hqF
      · rw [h] at hpow
        exact (Nat.dvd_add_right hqF).mp hpow
    have he := enough_factors hq.two_le hqL
    have hle := Nat.le_of_dvd hr hdiv
    omega
  by_contra h1
  have hmin := hlarge r.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd r)
  have hp : r.Prime := by
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self hr hnp
    have hlt := Nat.pow_lt_pow_left hmin (by decide : (2 : ℕ) ≠ 0)
    nlinarith
  have hr2 := hlarge r hp dvd_rfl
  exact no_prime_gap hp (by omega) hL hsize hF hd

private lemma gap_256 {n m : ℕ} (hn : 8 ≤ n) (hm : 2 ≤ m) :
    (n : ℤ) ^ 2 < 9 * |(n.factorial : ℤ) - (m : ℤ) ^ 256| := by
  by_contra! hs
  let d := ((n.factorial : ℤ) - (m : ℤ) ^ 256).natAbs
  have hgap : (d : ℤ) = |(n.factorial : ℤ) - (m : ℤ) ^ 256| := Int.natCast_natAbs _
  have hd : n.factorial = m ^ 256 + d ∨ m ^ 256 = n.factorial + d := by
    have he := (abs_eq (by positivity : 0 ≤ (d : ℤ))).mp hgap.symm
    have hm' : ((m ^ 256 : ℕ) : ℤ) = (m : ℤ) ^ 256 := by push_cast; rfl
    omega
  have hd0 : 0 < d := by
    have hne := factorial_ne_power (m := m) hn (by decide : 2 ≤ 256)
    omega
  have hbound : 9 * d ≤ n ^ 2 := by
    rw [← hgap] at hs
    exact_mod_cast hs
  have hn' : 32 ≤ n := by
    by_contra! h
    have hfac := Nat.factorial_le (show n ≤ 32 by omega)
    have hsq := Nat.pow_le_pow_left h.le 2
    have hgap' : (32 : ℕ).factorial + 32 ^ 2 < 2 ^ 256 := by decide +kernel
    have hpow := Nat.pow_le_pow_left hm 256
    omega
  obtain ⟨a, b, F, r, ha, hr, hf, he, hdiff, hmax⟩ := normalize_gap (by omega : 0 < m) hd0 hd
  rw [he] at hbound
  obtain ⟨L, hL, hF, hsize⟩ := reduced_range hn' ha hr hf hbound
  have hr1 := residual_one hL hF hr hsize hdiff hmax
  subst r
  rw [mul_one] at hbound
  rcases hdiff with hdiff | hdiff
  · have h8 : 8 ∣ F := (Nat.dvd_factorial (by decide) hL).trans hF
    have h8b := pow_mod_eight b
    omega
  · exact no_unit_gap hn' (by omega) hf hdiff

/-- An unconditional quadratic separation for every multiple of 256.
There is no upper bound on n. -/
theorem quadratic_gap_256_dvd (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m)
    (hk : 2 ≤ k) (h256 : 256 ∣ k) :
    (n : ℤ) ^ 2 < 9 * |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  obtain ⟨j, rfl⟩ := h256
  have hj : 0 < j := by omega
  have hbase : 2 ≤ m ^ j :=
    hm.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < m) hj)
  rw [Nat.mul_comm 256 j, pow_mul]
  simpa only [Nat.cast_pow] using gap_256 hn hbase

end Infinite

end Arxiv.«2610.25661»

#print axioms Arxiv.«2610.25661».quadratic_gap_five_dvd
#print axioms Arxiv.«2610.25661».quadratic_gap_256_dvd
