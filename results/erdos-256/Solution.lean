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
# Distinct exponents in Erdős problem 256

The definitions and the final statement follow Formal Conjectures, problem 256.
We prove the Bourgain–Chang bound with the stronger estimate O(√(n log n)).
A Fejér average of the exponential moment is controlled by the negative
first-order term of the radial logarithm. Choosing one exponent from each
of n complementary pairs produces a set of exactly the desired cardinality.

J. Bourgain and M.-C. Chang, *On a paper of Erdős and Szekeres*,
J. Anal. Math. (2018), 253–271.
-/

open Polynomial Metric Filter Real

open scoped Asymptotics

namespace Erdos256

-- The notation used in FormalConjecturesForMathlib.Analysis.Asymptotics.Basic.
local notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

/-- The supremum of $\lvert\prod_i (1 - z^{a_i})\rvert$ on the unit circle. -/
noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1)

/--
The strictly increasing analogue $f^*(n)$: the same infimum, but taken only over
$1 \le a_1 < \cdots < a_n$.
-/
noncomputable def fStar (n : ℕ) : ℝ :=
  sInf {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ StrictMono a ∧ M = supNorm a}

open Finset
open scoped ComplexConjugate

noncomputable section

/-! ## The triangular average -/

/-- The unnormalized Fejér average, including the diagonal. -/
private def avg (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (m + 1 : ℝ) * f 0 + 2 * ∑ j ∈ range m, ((m : ℝ) - j) * f (j + 1)

private lemma avg_add (m : ℕ) (f g : ℕ → ℝ) :
    avg m (fun a => f a + g a) = avg m f + avg m g := by
  simp only [avg, mul_add, sum_add_distrib]
  ring

private lemma avg_mul (m : ℕ) (b : ℝ) (f : ℕ → ℝ) :
    avg m (fun a => b * f a) = b * avg m f := by
  unfold avg
  rw [mul_add b, mul_left_comm b 2, mul_left_comm b ((m : ℝ) + 1), mul_sum _ _ b]
  simp only [mul_left_comm b]

private lemma avg_sum (m K : ℕ) (f : ℕ → ℕ → ℝ) :
    avg m (fun a => ∑ k ∈ range K, f k a) = ∑ k ∈ range K, avg m (f k) := by
  induction K with
  | zero => simp [avg]
  | succ K ih =>
    simp only [sum_range_succ]
    rw [avg_add, ih]

private lemma avg_mono (m : ℕ) {f g : ℕ → ℝ} (h : ∀ a, f a ≤ g a) :
    avg m f ≤ avg m g := by
  refine add_le_add (mul_le_mul_of_nonneg_left (h 0) (by positivity)) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro j hj
  have hle : (j : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
  exact mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hle)

private lemma avg_tendsto (m : ℕ) {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ a, Tendsto (fun k => f k a) atTop (nhds (g a))) :
    Tendsto (fun k => avg m (f k)) atTop (nhds (avg m g)) := by
  unfold avg
  exact (tendsto_const_nhds.mul (h 0)).add (tendsto_const_nhds.mul
    (tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (h (j + 1)))))

private lemma avg_step (m : ℕ) (f : ℕ → ℝ) :
    avg (m + 1) f = avg m f + f 0 + 2 * ∑ j ∈ range (m + 1), f (j + 1) := by
  have h : (∑ j ∈ range m, ((m : ℝ) + 1 - j) * f (j + 1)) =
      (∑ j ∈ range m, ((m : ℝ) - j) * f (j + 1)) + ∑ j ∈ range m, f (j + 1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [avg, Nat.cast_succ, sum_range_succ, h]
  ring

/-- On a single real Fourier mode the average is a squared geometric sum. -/
private lemma fejer (m : ℕ) (w : ℂ) (hw : ‖w‖ = 1) :
    avg m (fun a => (w ^ a).re) = Complex.normSq (∑ j ∈ range (m + 1), w ^ j) := by
  induction m with
  | zero => simp [avg]
  | succ m ih =>
    have h : ∑ j ∈ range (m + 1 + 1), w ^ j =
        (∑ j ∈ range (m + 1), w ^ j) * w + 1 := by
      rw [sum_range_succ', sum_mul, pow_zero]
      simp only [pow_succ]
    rw [avg_step, ih, h, Complex.normSq_add, Complex.normSq_mul,
      show Complex.normSq w = 1 by rw [Complex.normSq_eq_norm_sq, hw, one_pow]]
    simp only [pow_zero, Complex.one_re, map_one, mul_one,
      sum_mul, Complex.re_sum, pow_succ]

private lemma avg_const (m : ℕ) (c : ℝ) :
    avg m (fun _ => c) = c * (m + 1 : ℝ) ^ 2 := by
  have h := fejer m 1 norm_one
  simp only [one_pow, Complex.one_re, sum_const, card_range, nsmul_eq_mul, mul_one,
    Complex.normSq_eq_norm_sq, Complex.norm_natCast] at h
  rw [Nat.cast_succ] at h
  simpa only [mul_one, h] using avg_mul m c (fun _ => 1)

private def freq (m : ℕ) (z : ℂ) (k : ℕ) : ℝ :=
  avg m (fun a => ((z ^ a) ^ k).re)

private lemma freq_nonneg (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    0 ≤ freq m z k := by
  have he (a : ℕ) : (z ^ a) ^ k = (z ^ k) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
  simp only [freq, he]
  rw [fejer m _ (by simp [hz]), Complex.normSq_eq_norm_sq]
  exact sq_nonneg _

/-! ## An energy estimate for a decreasing Fourier series -/

private def poly (b : ℕ → ℝ) (K : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ range K, (b k : ℂ) * w ^ (k + 1)

private lemma poly_first (m : ℕ) (z : ℂ) (b : ℕ → ℝ) (K : ℕ) :
    avg m (fun a => (poly b K (z ^ a)).re) =
      ∑ k ∈ range K, b k * freq m z (k + 1) := by
  simp only [poly, Complex.re_sum, Complex.re_ofReal_mul]
  rw [avg_sum]
  exact sum_congr rfl fun k _ => avg_mul _ _ _

private lemma power_conj {w : ℂ} (hw : ‖w‖ = 1) {k l : ℕ} (hl : l < k) :
    w ^ (k + 1) * conj (w ^ (l + 1)) = w ^ (k - l) := by
  conv_lhs =>
    lhs
    rw [show k + 1 = k - l + (l + 1) by omega, pow_add]
  rw [mul_assoc, Complex.mul_conj']
  simp [hw]

/-- In the off-diagonal terms only the difference of the frequencies occurs. -/
private lemma poly_square (b : ℕ → ℝ) (K : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.normSq (poly b K w) =
      (∑ k ∈ range K, b k ^ 2) +
        2 * ∑ k ∈ range K, b k * ∑ l ∈ range k, b l * (w ^ (k - l)).re := by
  induction K with
  | zero => simp [poly]
  | succ K ih =>
    have hp : poly b (K + 1) w = (b K : ℂ) * w ^ (K + 1) + poly b K w := by
      rw [poly, sum_range_succ, add_comm]
      rfl
    have hdiag : Complex.normSq ((b K : ℂ) * w ^ (K + 1)) = b K ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        hw, one_pow, mul_one, sq_abs]
    have hcross : ((b K : ℂ) * w ^ (K + 1) * conj (poly b K w)).re =
        b K * ∑ l ∈ range K, b l * (w ^ (K - l)).re := by
      rw [poly, map_sum, mul_sum, Complex.re_sum, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [map_mul, Complex.conj_ofReal,
        show (b K : ℂ) * w ^ (K + 1) * (b l * conj (w ^ (l + 1))) =
          b K * (b l * (w ^ (K + 1) * conj (w ^ (l + 1)))) by ring,
        power_conj hw (mem_range.mp hl), Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [hp, Complex.normSq_add, hdiag, hcross, ih, sum_range_succ, sum_range_succ]
    ring

private lemma avg_square (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (b : ℕ → ℝ) (K : ℕ) :
    avg m (fun a => Complex.normSq (poly b K (z ^ a))) =
      (∑ k ∈ range K, b k ^ 2) * (m + 1 : ℝ) ^ 2 +
        2 * ∑ k ∈ range K, b k * ∑ l ∈ range k, b l * freq m z (k - l) := by
  have hw (a : ℕ) : ‖z ^ a‖ = 1 := by simp [hz]
  simp only [fun a => poly_square b K (hw a)]
  rw [avg_add, avg_const, avg_mul, avg_sum]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [avg_mul, avg_sum]
  congr 1
  exact sum_congr rfl fun l _ => avg_mul _ _ _

private lemma sum_triangle (f : ℕ → ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ range K, ∑ l ∈ range k, f k l) =
      ∑ l ∈ range K, ∑ k ∈ Ico (l + 1) K, f k l := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun l => ∑ k ∈ Ico (l + 1) (K + 1), f k l)]
    rw [Ico_self, sum_empty, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [sum_Ico_succ_top (show l + 1 ≤ K from mem_range.mp hl)]

/-- Reindex a pair of distinct frequencies by its lower endpoint and its gap.
Monotonicity bounds the coefficient at the upper endpoint by the one at the gap. -/
private lemma cross_le (K : ℕ) (b Z : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hd : Antitone b) (hZ : ∀ k, 0 ≤ Z k) :
    (∑ k ∈ range K, b k * ∑ l ∈ range k, b l * Z (k - l)) ≤
      (∑ l ∈ range K, b l) * ∑ i ∈ range K, b i * Z (i + 1) := by
  simp_rw [mul_sum (range _) (fun l => b l * Z (_ - l))]
  rw [sum_triangle, sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (K - (l + 1)), b l * (b i * Z (i + 1)) := by
      refine sum_le_sum fun i _ => ?_
      rw [show l + 1 + i - l = i + 1 by omega, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hd (by omega)) (hZ _)) (hb _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hb _)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
        (fun i _ _ => mul_nonneg (hb _) (hZ _))

private lemma first_nonneg (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (K : ℕ) :
    0 ≤ avg m (fun a => (poly b K (z ^ a)).re) := by
  rw [poly_first]
  exact sum_nonneg fun _ _ => mul_nonneg (hb _) (freq_nonneg _ hz _)

private lemma second_le (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (hd : Antitone b) {K : ℕ}
    (hs : (∑ k ∈ range K, b k ^ 2) ≤ 3) :
    avg m (fun a => Complex.normSq (poly b K (z ^ a))) ≤
      3 * (m + 1 : ℝ) ^ 2 +
      2 * ((∑ k ∈ range K, b k) * avg m (fun a => (poly b K (z ^ a)).re)) := by
  rw [avg_square _ hz, poly_first]
  exact add_le_add (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (cross_le K b _ hb hd (freq_nonneg m hz)) (by norm_num))

private lemma poly_abs {w : ℂ} (hw : ‖w‖ = 1) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (K : ℕ) : |(poly b K w).re| ≤ ∑ k ∈ range K, b k := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  exact sum_le_sum fun k _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _), norm_pow,
      hw, one_pow, mul_one]

private lemma exp_re_le (p : ℂ) (t : ℝ) (ht : |(-t) * p.re| ≤ 1) :
    exp (-t * p.re) - 1 ≤ (-t) * p.re + t ^ 2 * Complex.normSq p := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
  rw [mul_pow, neg_sq] at he
  have hn : p.re ^ 2 ≤ Complex.normSq p := by
    rw [Complex.normSq_apply, sq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  linarith only [he, mul_le_mul_of_nonneg_left hn (sq_nonneg t)]

/-- The negative linear term absorbs the off-diagonal quadratic contribution.
The estimate is uniform in the point on the circle, even near roots of unity. -/
private lemma moment_poly (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (hd : Antitone b) {K : ℕ}
    (hs : (∑ k ∈ range K, b k ^ 2) ≤ 3) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : 2 * t * (∑ k ∈ range K, b k) ≤ 1) :
    avg m (fun a => exp (-t * (poly b K (z ^ a)).re) - 1) ≤
      3 * (m + 1 : ℝ) ^ 2 * t ^ 2 := by
  let p (a : ℕ) := poly b K (z ^ a)
  have hstep (a : ℕ) : |(-t) * (p a).re| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg ht]
    refine (mul_le_mul_of_nonneg_left (poly_abs (show ‖z ^ a‖ = 1 by simp [hz]) hb K) ht).trans ?_
    linarith
  refine (avg_mono m (fun a => exp_re_le (p a) t (hstep a))).trans ?_
  rw [avg_add, avg_mul, avg_mul]
  have he := mul_le_mul_of_nonneg_left (second_le m hz hb hd hs) (sq_nonneg t)
  have hcost := mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg ht (first_nonneg m hz hb K))
  unfold p
  linarith only [he, hcost]

/-! ## The radial logarithm -/

private def coef (r : ℝ) (k : ℕ) : ℝ := r ^ (k + 1) / (k + 1 : ℝ)

private lemma coef_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ coef r k := by
  unfold coef
  positivity

private lemma coef_decreasing {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Antitone (coef r) := by
  intro i j hij
  unfold coef
  apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hr hr1.le (by omega))
    (by positivity)
  gcongr

private lemma coef_sum {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ range K, coef r k) ≤ -log (1 - r) := by
  have h : HasSum (coef r) (-log (1 - r)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hr])
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun k _ => coef_nonneg hr k)

private lemma coef_square {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ range K, coef r k ^ 2) ≤ 3 := by
  calc
    _ ≤ ∑ k ∈ range K, 1 / ((↑(k + 1 : ℕ) : ℝ) ^ 2) := by
      refine sum_le_sum fun k _ => ?_
      rw [coef, div_pow, Nat.cast_succ]
      exact div_le_div_of_nonneg_right
        (pow_le_one₀ (by positivity) (pow_le_one₀ hr hr1.le)) (by positivity)
    _ = ∑ k ∈ range (K + 1), 1 / (k : ℝ) ^ 2 := by rw [sum_range_succ']; simp
    _ ≤ π ^ 2 / 6 := by
      rw [← hasSum_zeta_two.tsum_eq]
      exact hasSum_zeta_two.summable.sum_le_tsum _ (fun k _ => by positivity)
    _ ≤ 3 := by nlinarith [Real.pi_lt_four, Real.pi_pos]

private def radLog (r : ℝ) (z : ℂ) (a : ℕ) : ℝ := log ‖1 - (r : ℂ) * z ^ a‖

private lemma poly_tendsto {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ = 1)
    (a : ℕ) :
    Tendsto (fun K => (poly (coef r) K (z ^ a)).re) atTop (nhds (-radLog r z a)) := by
  have h : ‖(r : ℂ) * z ^ a‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_pow, hz,
      one_pow, mul_one]
    exact hr1
  have he (k : ℕ) : (coef r k : ℂ) * (z ^ a) ^ (k + 1) =
      ((r : ℂ) * z ^ a) ^ (k + 1) / ((k : ℂ) + 1) := by
    simp only [coef, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, mul_pow, div_mul_eq_mul_div]
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (Complex.hasSum_taylorSeries_neg_log' h).tendsto_sum_nat
  simpa only [poly, he, Function.comp_def, Complex.neg_re, Complex.log_re, radLog] using ht

/-- Pass from the partial sums to log ‖1 − r zᵃ‖ after taking the finite
triangular average. No estimate depends on the argument of z. -/
private lemma moment (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : 2 * t * (-log (1 - r)) ≤ 1) :
    avg m (fun a => exp (t * radLog r z a) - 1) ≤ 3 * (m + 1 : ℝ) ^ 2 * t ^ 2 := by
  let f (K a : ℕ) := exp (-t * (poly (coef r) K (z ^ a)).re) - 1
  have hlim (a : ℕ) :
      Tendsto (fun K => f K a) atTop (nhds (exp (t * radLog r z a) - 1)) := by
    simpa only [neg_mul_neg, f] using
      (((poly_tendsto hr hr1 hz a).const_mul (-t)).rexp.sub_const 1)
  apply le_of_tendsto (avg_tendsto m (f := f) hlim)
  exact Eventually.of_forall fun K => moment_poly m hz (coef_nonneg hr)
    (coef_decreasing hr hr1) (coef_square hr hr1 K) ht
    ((mul_le_mul_of_nonneg_left (coef_sum hr hr1 K) (by positivity)).trans hsmall)

/-! ## Choosing one member of each pair -/

/-- A one-step upper bound on the log of a Bernoulli exponential moment. -/
private def cost (p x y : ℝ) : ℝ := p * (exp x - 1) + (1 - p) * (exp y - 1)

private lemma cost_le (p x y u : ℝ) :
    p * exp (u + (x - cost p x y)) + (1 - p) * exp (u + (y - cost p x y)) ≤ exp u := by
  let c := cost p x y
  have he : p * exp x + (1 - p) * exp y ≤ exp c := by
    refine le_trans ?_ (Real.add_one_le_exp c)
    unfold c cost
    exact le_of_eq (by ring)
  calc
    _ = exp (u - c) * (p * exp x + (1 - p) * exp y) := by
      rw [show u + (x - cost p x y) = u - c + x by unfold c; ring,
        show u + (y - cost p x y) = u - c + y by unfold c; ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ exp (u - c) * exp c := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = exp u := by rw [← Real.exp_add, sub_add_cancel]

private lemma select_one {J : Type} [Fintype J] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (u : J → ℝ) (g : Bool → J → ℝ) :
    ∃ b : Bool, (∑ j, exp (u j + (g b j - cost p (g true j) (g false j)))) ≤
      ∑ j, exp (u j) := by
  let w (b : Bool) := ∑ j, exp (u j + (g b j - cost p (g true j) (g false j)))
  have h : p * w true + (1 - p) * w false ≤ ∑ j, exp (u j) := by
    unfold w
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => cost_le ..
  rcases le_total (w true) (w false) with he | he
  · exact ⟨true, le_trans (by nlinarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp')]) h⟩
  · exact ⟨false, le_trans (by nlinarith only [mul_le_mul_of_nonneg_left he hp]) h⟩

/-- Conditional expectations, applied simultaneously to a finite family of tests. -/
private lemma select_all {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (g : I → Bool → J → ℝ) :
    ∃ c : I → Bool, ∀ j, exp ((∑ i, g i (c i) j) -
      ∑ i, cost (p i) (g i true j) (g i false j)) ≤ Fintype.card J := by
  classical
  let D (i : I) (b : Bool) (j : J) := g i b j - cost (p i) (g i true j) (g i false j)
  have aux (s : Finset I) : ∃ c : I → Bool,
      (∑ j, exp (∑ i ∈ s, D i (c i) j)) ≤ Fintype.card J := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => true, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c, hc⟩ := ih
      let u := fun j => ∑ l ∈ s, D l (c l) j
      obtain ⟨q, hq⟩ := select_one (hp i) (hp' i) u (g i)
      let b := Function.update c i q
      refine ⟨b, ?_⟩
      have hb (j : J) : ∑ l ∈ insert i s, D l (b l) j = u j + D i q j := by
        rw [sum_insert hi, add_comm, show b i = q from Function.update_self ..]
        exact congrArg (· + D i q j) (sum_congr rfl fun l hl => by
          rw [show b l = c l from Function.update_of_ne (by grind : l ≠ i) ..])
      simp_rw [hb]
      exact hq.trans hc
  obtain ⟨c, hc⟩ := aux univ
  refine ⟨c, fun j => ?_⟩
  rw [← sum_sub_distrib]
  exact (single_le_sum (f := fun l => exp (∑ i, D i (c i) l)) (fun _ _ =>
    (Real.exp_pos _).le) (mem_univ j)).trans hc

/-! ## Complementary Fejér probabilities -/

private def pick {n : ℕ} (i : Fin n) (b : Bool) : ℕ :=
  if b then i.val + 1 else 2 * n - i.val

private def prob {n : ℕ} (i : Fin n) : ℝ := (2 * (n : ℝ) - i.val) / (2 * n + 1)

private lemma prob_bounds {n : ℕ} (i : Fin n) : 0 ≤ prob i ∧ prob i ≤ 1 := by
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  unfold prob
  exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩

private lemma pick_bounds {n : ℕ} (i : Fin n) (b : Bool) : 1 ≤ pick i b ∧ pick i b ≤ 2 * n := by
  unfold pick
  split <;> omega

private lemma pick_injective {n : ℕ} (c : Fin n → Bool) :
    Function.Injective (fun i => pick i (c i)) := by
  intro i j he
  apply Fin.ext
  simp only [pick] at he
  split_ifs at he <;> omega

/-- There are 2n possible positive exponents. Pair j with 2n+1-j so their
Fejér probabilities add to one. This enforces exactly n distinct exponents. -/
private lemma avg_pairs (n : ℕ) (f : ℕ → ℝ) :
    avg (2 * n) f = (2 * (n : ℝ) + 1) * (f 0 + 2 * ∑ i : Fin n,
      (prob i * f (pick i true) + (1 - prob i) * f (pick i false))) := by
  let F (j : ℕ) := (2 * (n : ℝ) - j) * f (j + 1)
  have hsplit : (∑ j ∈ range (2 * n), F j) =
      ∑ i : Fin n, (F i.val + F (n + (n - 1 - i.val))) := by
    rw [two_mul, sum_range_add, ← sum_range_reflect (fun k => F (n + k)),
      ← sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => F j + F (n + (n - 1 - j)))]
  have he (i : Fin n) : F i.val + F (n + (n - 1 - i.val)) =
      (2 * (n : ℝ) + 1) * (prob i * f (pick i true) + (1 - prob i) * f (pick i false)) := by
    have h1 : n + (n - 1 - i.val) + 1 = 2 * n - i.val := by omega
    have h2 : ((n + (n - 1 - i.val) : ℕ) : ℝ) = 2 * n - 1 - i.val := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    simp only [F, h1, h2, prob, pick, ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  simp only [avg, Nat.cast_mul, Nat.cast_ofNat]
  change (2 * (n : ℝ) + 1) * f 0 + 2 * (∑ j ∈ range (2 * n), F j) = _
  rw [hsplit]
  simp_rw [he]
  rw [← mul_sum]
  ring

/-- The omitted diagonal contributes at most 1/2, since exp(x) − 1 ≥ −1. -/
private lemma paired_moment {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : 2 * t * (-log (1 - r)) ≤ 1) :
    (∑ i : Fin n, cost (prob i) (t * radLog r z (pick i true))
      (t * radLog r z (pick i false))) ≤ (3 * (2 * (n : ℝ) + 1) * t ^ 2 + 1) / 2 := by
  have h := moment (2 * n) hz hr hr1 ht hsmall
  rw [avg_pairs, Nat.cast_mul, Nat.cast_ofNat] at h
  let s := ∑ i : Fin n, cost (prob i) (t * radLog r z (pick i true))
    (t * radLog r z (pick i false))
  have h' : exp (t * radLog r z 0) - 1 + 2 * s ≤ 3 * (2 * (n : ℝ) + 1) * t ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (n : ℝ) + 1 by positivity)
    exact h.trans_eq (by ring)
  change s ≤ _
  linarith [Real.exp_pos (t * radLog r z 0)]

/-! ## A grid on the unit circle -/

private def cis (x : ℝ) := Complex.exp (Complex.I * x)

private lemma norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

private lemma cis_lipschitz (x y : ℝ) : ‖cis x - cis y‖ ≤ |x - y| := by
  have h : cis x - cis y = (cis (x - y) - 1) * cis y := by
    rw [sub_mul, one_mul]
    congr 1
    simp only [cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, sub_add_cancel]
  rw [h, norm_mul, norm_cis, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private abbrev Grid (n : ℕ) := Fin (8 * n ^ 4 + 1)

private def sample {n : ℕ} (j : Grid n) : ℂ :=
  cis (j.val / (n : ℝ) ^ 4 - 4)

private lemma grid_covers {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ j : Grid n, ‖z - sample j‖ ≤ 1 / (n : ℝ) ^ 4 := by
  have hn4 : 0 < (n : ℝ) ^ 4 := by positivity
  let x := (z.arg + 4) * (n : ℝ) ^ 4
  have hx : 0 ≤ x := mul_nonneg (by linarith [Complex.neg_pi_lt_arg z, Real.pi_lt_four]) hn4.le
  have hu : x ≤ 8 * (n : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith [Complex.arg_le_pi z, Real.pi_lt_four]) hn4.le
  have hi : ⌊x⌋₊ ≤ 8 * n ^ 4 := by exact_mod_cast (Nat.floor_le hx).trans hu
  let j : Grid n := ⟨⌊x⌋₊, Nat.lt_succ_of_le hi⟩
  have hz' : cis z.arg = z := by
    simpa [hz, cis, mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  refine ⟨j, ?_⟩
  rw [← hz', sample]
  refine (cis_lipschitz _ _).trans ?_
  change |z.arg - ((⌊x⌋₊ : ℝ) / (n : ℝ) ^ 4 - 4)| ≤ _
  have he : z.arg - ((⌊x⌋₊ : ℝ) / (n : ℝ) ^ 4 - 4) =
      (x - ⌊x⌋₊) / (n : ℝ) ^ 4 := by
    dsimp [x]
    field_simp
    ring
  rw [he, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) hn4.le)]
  exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hn4.le

private lemma norm_pow_diff {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (a : ℕ) :
    ‖z ^ a - w ^ a‖ ≤ a * ‖z - w‖ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    calc
      _ = ‖(z ^ a - w ^ a) * z + w ^ a * (z - w)‖ := by ring_nf
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, hz, hw, one_pow, mul_one, one_mul]
        exact add_le_add_left ih _

private lemma log_ge_one {n : ℕ} (hn : 4 ≤ n) : 1 ≤ log n := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.le_log_iff_exp_le (by linarith : 0 < (n : ℝ))).mpr (by
    linarith [Real.exp_one_lt_d9])

private def inward (m : ℕ) := 1 - 1 / (m : ℝ)

private lemma inward_bounds {m : ℕ} (hm : 4 ≤ m) :
    0 ≤ inward m ∧ inward m < 1 ∧ -log (1 - inward m) = log m := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  unfold inward
  refine ⟨sub_nonneg.mpr ((div_le_one hm0).mpr (by linarith)), sub_lt_self _ (by positivity), ?_⟩
  rw [sub_sub_cancel, one_div, Real.log_inv, neg_neg]

private lemma radial_bounds {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    1 - r ≤ ‖1 - (r : ℂ) * w‖ ∧ r * ‖1 - w‖ ≤ ‖1 - (r : ℂ) * w‖ := by
  rw [← Complex.real_smul]
  have hnorm : ‖r • w‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hw, mul_one]
  constructor
  · simpa only [norm_one, hnorm] using norm_sub_norm_le (1 : ℂ) (r • w)
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    rw [mul_pow]
    have hsq : r ^ 2 ≤ r := by nlinarith
    refine (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans ?_
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, hnorm, hw, norm_one]
    nlinarith [sq_nonneg (r - 1)]

/-- The radial regularization costs at most 3/m per factor, including the
error of moving to the nearest point on the grid. -/
private lemma norm_le_radial {m a : ℕ} (hm : 4 ≤ m) (ha : a ≤ m)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hd : ‖z - w‖ ≤ 1 / (m : ℝ) ^ 4) :
    ‖1 - z ^ a‖ ≤ exp (radLog (inward m) w a + 3 / (m : ℝ)) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨hr, hr1, _⟩ := inward_bounds hm
  let x := ‖1 - (inward m : ℂ) * w ^ a‖
  obtain ⟨hl, hd'⟩ := radial_bounds (show ‖w ^ a‖ = 1 by simp [hw]) hr hr1
  have hx : 1 / (m : ℝ) ≤ x := by simpa [x, inward] using hl
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hscale : 1 ≤ (1 + 2 / (m : ℝ)) * inward m := by
    unfold inward
    field_simp
    linarith
  have hmain : ‖1 - w ^ a‖ ≤ (1 + 2 / (m : ℝ)) * x := by
    calc
      _ ≤ ((1 + 2 / (m : ℝ)) * inward m) * ‖1 - w ^ a‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hscale
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hdiff : ‖w ^ a - z ^ a‖ ≤ (1 / (m : ℝ)) * x := by
    rw [norm_sub_rev]
    refine (norm_pow_diff hz hw a).trans ?_
    calc
      _ ≤ (m : ℝ) * (1 / (m : ℝ) ^ 4) := by gcongr
      _ ≤ (1 / (m : ℝ)) * (1 / (m : ℝ)) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  rw [Real.exp_add, show radLog (inward m) w a = log x from rfl, Real.exp_log hx0]
  calc
    _ ≤ ‖1 - w ^ a‖ + ‖w ^ a - z ^ a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 + 2 / (m : ℝ)) * x + 1 / (m : ℝ) * x := add_le_add hmain hdiff
    _ = x * (3 / (m : ℝ) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx0.le

private lemma mesh_cost {m : ℕ} (hm : 4 ≤ m) :
    (Fintype.card (Grid m) : ℝ) ≤ exp (8 * log m) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have he : exp (8 * log m) = (m : ℝ) ^ 8 := by
    rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hm0]
  rw [he, Fintype.card_fin]
  have h4 : 4 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm _
  exact_mod_cast (by nlinarith [Nat.mul_le_mul_right (m ^ 4) h4] :
    8 * m ^ 4 + 1 ≤ m ^ 8)

/-! ## The supremum and the strictly increasing tuples -/

private lemma norm_prod_le_two_pow {n : ℕ} (a : Fin n → ℕ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖∏ i, (1 - z ^ a i)‖ ≤ 2 ^ n := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [norm_prod]
  calc
    ∏ i, ‖1 - z ^ a i‖ ≤ ∏ _i : Fin n, (2 : ℝ) := by
      gcongr with i
      calc
        ‖1 - z ^ a i‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ a i‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz]; norm_num
    _ = 2 ^ n := by simp

private lemma bddAbove_image {n : ℕ} (a : Fin n → ℕ) :
    BddAbove ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1) := by
  refine ⟨2 ^ n, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact norm_prod_le_two_pow a hz

private lemma one_le_supNorm {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    1 ≤ supNorm a := by
  let P : ℂ → ℂ := fun z => ∏ i, (1 - z ^ a i)
  have hP : Differentiable ℂ P := by unfold P; fun_prop
  have hbound (z : ℂ) (hz : z ∈ frontier (ball (0 : ℂ) 1)) : ‖P z‖ ≤ supNorm a := by
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
    exact le_csSup (bddAbove_image a) ⟨z, hz, rfl⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) hP.diffContOnCl hbound
    (subset_closure (mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  have h0 : P 0 = 1 := prod_eq_one fun i _ => by
    rw [zero_pow (show a i ≠ 0 by have := ha i; omega), sub_zero]
  rwa [h0, norm_one] at h

private lemma one_le_fStar (n : ℕ) : 1 ≤ fStar n := by
  refine le_csInf ⟨_, fun i => i.val + 1, fun _ => Nat.succ_pos _, ?_, rfl⟩ ?_
  · intro i j hij
    exact Nat.succ_lt_succ hij
  · rintro _ ⟨a, ha, _, rfl⟩
    exact one_le_supNorm a ha

/-- Sorting preserves the product and makes the exponent tuple strictly increasing. -/
private lemma sorted_family {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ 2 * n)
    (hi : Function.Injective a) {B : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖∏ i, (1 - z ^ a i)‖ ≤ B) :
    ∃ b : Fin n → ℕ, StrictMono b ∧ (∀ i, 1 ≤ b i ∧ b i ≤ 2 * n) ∧ supNorm b ≤ B := by
  refine ⟨a ∘ Tuple.sort a, (Tuple.monotone_sort a).strictMono_of_injective
    (hi.comp (Tuple.sort a).injective), fun i => ha _, ?_⟩
  refine csSup_le ⟨_, 1, by simp, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hz
  change ‖∏ i, (1 - z ^ a (Tuple.sort a i))‖ ≤ B
  rw [Equiv.prod_comp (Tuple.sort a) (fun j => 1 - z ^ a j)]
  exact hb z hz

/-! ## Balancing the grid cost and the exponential moment -/

private def scale (m : ℕ) := √(log m / (m : ℝ))

private def target (m : ℕ) := √((m : ℝ) * log m)

private lemma scale_bounds {m : ℕ} (hm : 4 ≤ m) :
    0 < scale m ∧ (m : ℝ) * scale m ^ 2 = log m ∧ scale m * target m = log m ∧
    1 ≤ target m := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hl := log_ge_one hm
  have hl' : 0 < log m := by linarith
  unfold scale target
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hm0.ne']
  · rw [← Real.sqrt_mul (by positivity), show log m / (m : ℝ) * (m * log m) =
        log m * log m by field_simp, Real.sqrt_mul_self hl'.le]
  · exact Real.one_le_sqrt.mpr (by nlinarith)

private lemma scale_small {m : ℕ} (hm : 4 ≤ m) (h : 4 * log m ^ 3 ≤ (m : ℝ)) :
    2 * scale m * (-log (1 - inward m)) ≤ 1 := by
  have ht := (scale_bounds hm).2.1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [(inward_bounds hm).2.2]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
  apply le_of_mul_le_mul_left _ hm0
  calc
    _ = 4 * ((m : ℝ) * scale m ^ 2) * log m ^ 2 := by ring
    _ = 4 * log m ^ 3 := by rw [ht]; ring
    _ ≤ _ := by simpa using h

private lemma cost_bound {n m : ℕ} (hm : 4 ≤ m) (he : 2 * n = m)
    (hsmall : 4 * log m ^ 3 ≤ (m : ℝ)) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ i : Fin n, cost (prob i) (scale m * radLog (inward m) z (pick i true))
      (scale m * radLog (inward m) z (pick i false))) ≤ 4 * log m := by
  obtain ⟨ht, hs, _⟩ := scale_bounds hm
  obtain ⟨hr, hr1, _⟩ := inward_bounds hm
  refine (paired_moment hz hr hr1 ht.le (scale_small hm hsmall)).trans ?_
  rw [show 2 * (n : ℝ) = m by exact_mod_cast he]
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have ht' : scale m ^ 2 ≤ (m : ℝ) * scale m ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  linarith [log_ge_one hm]

private lemma grid_selection {n m : ℕ} (hm : 4 ≤ m) (he : 2 * n = m)
    (hsmall : 4 * log m ^ 3 ≤ (m : ℝ)) :
    ∃ c : Fin n → Bool, ∀ j : Grid m,
      ∑ i : Fin n, radLog (inward m) (sample j) (pick i (c i)) ≤ 12 * target m := by
  let g (i : Fin n) (b : Bool) (j : Grid m) :=
    scale m * radLog (inward m) (sample j) (pick i b)
  obtain ⟨c, hc⟩ := select_all prob (fun i => (prob_bounds i).1) (fun i => (prob_bounds i).2) g
  obtain ⟨ht, _, heq, _⟩ := scale_bounds hm
  refine ⟨c, fun j => ?_⟩
  have hj := Real.exp_le_exp.mp ((hc j).trans (mesh_cost hm))
  have hcost := cost_bound hm he hsmall (show ‖sample j‖ = 1 from norm_cis _)
  unfold g at hj
  rw [← mul_sum] at hj
  apply le_of_mul_le_mul_left _ ht
  rw [mul_left_comm (scale m) 12, heq]
  linarith only [hj, hcost]

private lemma unit_bound {n m : ℕ} (hm : 4 ≤ m) (he : 2 * n = m) (c : Fin n → Bool)
    (hc : ∀ j : Grid m, ∑ i : Fin n, radLog (inward m) (sample j) (pick i (c i)) ≤
      12 * target m) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∏ i : Fin n, (1 - z ^ pick i (c i))‖ ≤ exp (15 * target m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨j, hj⟩ := grid_covers (show 0 < m by omega) hz
  rw [norm_prod]
  have hf (i : Fin n) := norm_le_radial hm ((pick_bounds i (c i)).2.trans_eq he) hz
    (show ‖sample j‖ = 1 from norm_cis _) hj
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have herror : (n : ℝ) * (3 / (m : ℝ)) ≤ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ hm0]
    have : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    linarith
  linarith [hc j, (scale_bounds hm).2.2.2]

private lemma target_double {n : ℕ} (hn : 4 ≤ n) : target (2 * n) ≤ 2 * target n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : log 2 ≤ log n := Real.log_le_log (by norm_num) (by linarith)
  have h : ((↑(2 * n : ℕ) : ℝ) * log (2 * n : ℕ)) ≤ 4 * ((n : ℝ) * log n) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hn0.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hl hn0.le]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by norm_num]
  rfl

/-- A finite version. The n selected exponents all lie in the interval [1, 2n]. -/
theorem exists_strict_exponents (n : ℕ) (hn : 4 ≤ n)
    (hsmall : 4 * log (2 * n : ℕ) ^ 3 ≤ (↑(2 * n : ℕ) : ℝ)) :
    ∃ a : Fin n → ℕ, StrictMono a ∧ (∀ i, 1 ≤ a i ∧ a i ≤ 2 * n) ∧
      supNorm a ≤ exp (30 * √((n : ℝ) * log n)) := by
  have hm : 4 ≤ 2 * n := by omega
  obtain ⟨c, hc⟩ := grid_selection hm rfl hsmall
  apply sorted_family (fun i => pick i (c i)) (fun i => pick_bounds i (c i)) (pick_injective c)
  intro z hz
  refine (unit_bound hm rfl c hc z hz).trans (Real.exp_monotone ?_)
  change 15 * target (2 * n) ≤ 30 * target n
  linarith [target_double hn]

private lemma log_fStar_bound {n : ℕ} (hn : 4 ≤ n)
    (hsmall : 4 * log (2 * n : ℕ) ^ 3 ≤ (↑(2 * n : ℕ) : ℝ)) :
    log (fStar n) ≤ 30 * target n := by
  obtain ⟨a, hi, ha, hbound⟩ := exists_strict_exponents n hn hsmall
  have hlow : BddBelow {M | ∃ b : Fin n → ℕ, (∀ i, 1 ≤ b i) ∧ StrictMono b ∧
      M = supNorm b} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b, h, _, rfl⟩
    exact one_le_supNorm b h
  have h : fStar n ≤ supNorm a := csInf_le hlow ⟨a, fun i => (ha i).1, hi, rfl⟩
  have hpos : 0 < fStar n := zero_lt_one.trans_le (one_le_fStar n)
  exact (Real.log_le_iff_le_exp hpos).mpr (h.trans hbound)

private lemma small_eventually :
    ∀ᶠ n : ℕ in atTop, 4 * log (2 * n : ℕ) ^ 3 ≤ (↑(2 * n : ℕ) : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (↑(2 * n : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [ht.eventually h] with n hn
  simp only [id_eq, Real.norm_eq_abs, Nat.abs_cast] at hn
  linarith [le_abs_self (log (2 * n : ℕ) ^ 3)]

/-- A stronger estimate for the strictly increasing version of the problem. -/
theorem log_fStar_isBigO_sqrt :
    (fun n ↦ log (fStar n)) ≪ (fun n ↦ ((n : ℝ) * log n) ^ (1 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 30 ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ), small_eventually] with n hn hsmall
  simp only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.log_nonneg (one_le_fStar n)), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact log_fStar_bound hn hsmall

/-- The Bourgain–Chang bound for strictly increasing positive exponents. -/
theorem erdos_256.variants.bourgain_chang :
    (fun n ↦ log (fStar n)) ≪
      (fun n ↦ ((n : ℝ) * log n) ^ (1 / 2 : ℝ) * log (log n)) := by
  apply log_fStar_isBigO_sqrt.trans
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have ht : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  rw [one_mul, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (hn.trans (le_abs_self _))

end

end Erdos256

#print axioms Erdos256.exists_strict_exponents
#print axioms Erdos256.log_fStar_isBigO_sqrt
#print axioms Erdos256.erdos_256.variants.bourgain_chang
