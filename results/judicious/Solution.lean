import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset

namespace Arxiv.«2611.13660»

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

private def miss (s : Finset V) (f : V → Fin r) (i : Fin r) : ℝ :=
  if ∃ v ∈ s, f v = i then 0 else 1

private theorem miss_sum (hr : 2 ≤ r) (s : Finset V) (i : Fin r) :
    ∑ f : V → Fin r, miss s f i =
      (Fintype.card (V → Fin r) : ℝ) * (((r : ℝ) - 1) / r) ^ s.card := by
  let A : V → Finset (Fin r) := fun v ↦ if v ∈ s then univ.erase i else univ
  have hm (f : V → Fin r) : miss s f i = if f ∈ Fintype.piFinset A then 1 else 0 := by
    have hiff : f ∈ Fintype.piFinset A ↔ ¬ ∃ v ∈ s, f v = i := by
      rw [Fintype.mem_piFinset]
      push Not
      apply forall_congr'
      intro v
      by_cases hv : v ∈ s <;> simp [A, hv]
    simp only [miss, hiff, ite_not]
  have hp (v : V) : ((A v).card : ℝ) =
      (r : ℝ) * (if v ∈ s then ((r : ℝ) - 1) / r else 1) := by
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    by_cases hv : v ∈ s
    · simp [A, hv, card_erase_of_mem, Nat.cast_sub (show 1 ≤ r by omega)]
      field_simp
    · simp [A, hv]
  simp_rw [hm]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one,
    Fintype.card_piFinset, Nat.cast_prod]
  simp_rw [hp]
  rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, prod_const]
  simp

omit [Fintype V] in
private theorem miss_mul (e d : Finset V) (f : V → Fin r) (i : Fin r) :
    miss e f i * miss d f i = miss (e ∪ d) f i := by
  have hu : (∃ v ∈ e ∪ d, f v = i) ↔ (∃ v ∈ e, f v = i) ∨ (∃ v ∈ d, f v = i) := by
    simp only [mem_union, or_and_right, exists_or]
  unfold miss
  simp only [hu]
  by_cases h : ∃ v ∈ e, f v = i <;> by_cases g : ∃ v ∈ d, f v = i <;> simp [h, g]

private theorem centered_pair (hr : 2 ≤ r) (i : Fin r)
    (e d : Finset V) (he : e.card = r) (hd : d.card = r) :
    let p : ℝ := ((r : ℝ) - 1) / r
    ∑ f : V → Fin r, (miss e f i - p ^ r) * (miss d f i - p ^ r) =
      (Fintype.card (V → Fin r) : ℝ) * (p ^ (e ∪ d).card - (p ^ r)^2) := by
  dsimp only
  simp_rw [sub_mul, mul_sub, miss_mul, sum_sub_distrib, ← sum_mul, ← mul_sum,
    miss_sum hr, he, hd]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

private theorem sum_sq_misses (hr : 2 ≤ r) (i : Fin r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r) :
    let p : ℝ := ((r : ℝ) - 1) / r
    ∑ f : V → Fin r, (∑ e ∈ E, (miss e f i - p ^ r))^2 =
      (Fintype.card (V → Fin r) : ℝ) *
        ∑ e ∈ E, ∑ d ∈ E, (p ^ (e ∪ d).card - (p ^ r)^2) := by
  dsimp only
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  simpa only [sq, union_comm d e] using centered_pair hr i d e (hE d hd) (hE e he)

omit [Fintype V] [DecidableEq V] in
private theorem error_eq (E : Finset (Finset V)) (f : V → Fin r) (i : Fin r) (q : ℝ) :
    (1 - q) * E.card - ((E.filter fun e ↦ ∃ v ∈ e, f v = i).card : ℝ) =
      ∑ e ∈ E, (miss e f i - q) := by
  have hm (e : Finset V) : miss e f i =
      1 - (if ∃ v ∈ e, f v = i then (1 : ℝ) else 0) := by
    unfold miss
    split <;> norm_num
  simp_rw [hm]
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- Exact second moment, summed over all vertex colorings, for a single class.
The sum over ordered pairs contains the exact covariance, including the diagonal. -/
theorem judicious_second_moment (hr : 2 ≤ r) (i : Fin r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r) :
    let p : ℝ := ((r : ℝ) - 1) / r
    ∑ f : V → Fin r,
      ((1 - p ^ r) * E.card - ((E.filter fun e ↦ ∃ v ∈ e, f v = i).card : ℝ))^2 =
      (Fintype.card (V → Fin r) : ℝ) *
        ∑ e ∈ E, ∑ d ∈ E, (p ^ (e ∪ d).card - (p ^ r)^2) := by
  dsimp only
  simp_rw [error_eq]
  exact sum_sq_misses hr i E hE

private theorem error_sum_zero (hr : 2 ≤ r) (i : Fin r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r) :
    let p : ℝ := ((r : ℝ) - 1) / r
    ∑ f : V → Fin r,
      ((1 - p ^ r) * E.card - ((E.filter fun e ↦ ∃ v ∈ e, f v = i).card : ℝ)) = 0 := by
  dsimp only
  simp_rw [error_eq]
  rw [sum_comm]
  apply sum_eq_zero
  intro e he
  rw [sum_sub_distrib, miss_sum hr, hE e he, sum_const, card_univ, nsmul_eq_mul, sub_self]

private theorem simultaneous_deviation {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (hr : 2 ≤ r) (X : Ω → Fin r → ℝ) (B : ℝ)
    (hz : ∀ i, ∑ w, X w i = 0)
    (hv : ∀ i, ∑ w, X w i ^ 2 = (Fintype.card Ω : ℝ) * B) :
    ∃ w, ∀ i, X w i ≤ Real.sqrt (((r : ℝ) - 1) * B) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrp : 0 < (r : ℝ) - 1 := by linarith
  have hB : 0 ≤ B := by
    have h := hv ⟨0, by omega⟩
    have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
    apply nonneg_of_mul_nonneg_right _ hp
    rw [← h]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  let t := Real.sqrt (B / ((r : ℝ) - 1))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hB' : B = ((r : ℝ) - 1) * t ^ 2 := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hi (i : Fin r) : ∑ w, (X w i + t) ^ 2 = (Fintype.card Ω : ℝ) * (B + t ^ 2) := by
    simp_rw [add_sq]
    rw [sum_add_distrib, sum_add_distrib, hv, ← sum_mul, ← mul_sum, hz,
      sum_const, card_univ, nsmul_eq_mul]
    ring
  have hav : (∑ w, ∑ i : Fin r, (X w i + t)^2) = ∑ _w : Ω, ((r : ℝ) * t)^2 := by
    rw [sum_comm]
    simp_rw [hi]
    rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul, hB']
    ring
  obtain ⟨w, _, hw⟩ := exists_le_of_sum_le univ_nonempty hav.le
  refine ⟨w, fun i ↦ ?_⟩
  have hsq : (X w i + t)^2 ≤ ((r : ℝ) * t)^2 :=
    le_trans (single_le_sum (f := fun j ↦ (X w j + t)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)) hw
  have hle := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_sq (by positivity)] at hle
  rw [hB', show ((r : ℝ) - 1) * (((r : ℝ) - 1) * t^2) = (((r : ℝ) - 1) * t)^2 by ring,
    Real.sqrt_sq (by positivity)]
  linarith

/-- Simultaneous one-sided coverage, using the full covariance matrix. The
translation by the optimal constant saves one color in the error factor. -/
theorem judicious_cantelli_bound (r : ℕ) (hr : 2 ≤ r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r) :
    let p : ℝ := ((r : ℝ) - 1) / r
    ∃ f : V → Fin r, ∀ i : Fin r,
      (1 - p ^ r) * E.card -
        Real.sqrt (((r : ℝ) - 1) * ∑ e ∈ E, ∑ d ∈ E, (p ^ (e ∪ d).card - (p ^ r)^2)) ≤
        (E.filter fun e ↦ ∃ v ∈ e, f v = i).card := by
  intro p
  let X (f : V → Fin r) (i : Fin r) :=
    (1 - p ^ r) * E.card - ((E.filter fun e ↦ ∃ v ∈ e, f v = i).card : ℝ)
  let B := ∑ e ∈ E, ∑ d ∈ E, (p ^ (e ∪ d).card - (p ^ r)^2)
  let : Nonempty (V → Fin r) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  obtain ⟨f, hf⟩ := simultaneous_deviation hr X B
    (fun i ↦ error_sum_zero hr i E hE) (fun i ↦ judicious_second_moment hr i E hE)
  exact ⟨f, fun i ↦ sub_le_comm.mp (hf i)⟩

omit [Fintype V] in
private theorem pair_chord {p : ℝ} (hp : 0 < p) (hr : 2 ≤ r)
    (e d : Finset V) (he : e.card = r) (hd : d.card = r) :
    p ^ (e ∪ d).card - (p ^ r)^2 ≤
      (p ^ r * (1 - p ^ r) / r) * (e ∩ d).card := by
  have hrp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let w := ((e ∩ d).card : ℝ) / r
  have hw : 0 ≤ w := by unfold w; positivity
  have hle : w ≤ 1 := by
    unfold w
    rw [div_le_one hrp]
    exact_mod_cast (card_le_card (inter_subset_left : e ∩ d ⊆ e)).trans_eq he
  have hex : w * (r : ℝ) + (1 - w) * (↑(r + r : ℕ) : ℝ) = ↑(e ∪ d).card := by
    have hcard := card_union_add_card_inter e d
    rw [he, hd] at hcard
    have hc : ((e ∪ d).card : ℝ) + (e ∩ d).card = (r : ℝ) + r := by exact_mod_cast hcard
    rw [Nat.cast_add, ← hc]
    unfold w
    field_simp
    nlinarith
  have h := (convexOn_rpow_left hp).2 (Set.mem_univ (r : ℝ)) (Set.mem_univ (↑(r + r : ℕ) : ℝ))
    hw (sub_nonneg.mpr hle) (by ring)
  simp only [smul_eq_mul, hex, Real.rpow_natCast, pow_add] at h
  calc
    _ ≤ w * p ^ r + (1 - w) * (p ^ r * p ^ r) - (p ^ r)^2 := by linarith
    _ = _ := by unfold w; ring

omit [Fintype V] in
private theorem inter_degree (E : Finset (Finset V)) (e : Finset V) :
    (∑ d ∈ E, (e ∩ d).card) = ∑ v ∈ e, (E.filter fun d ↦ v ∈ d).card := by
  calc
    _ = ∑ d ∈ E, ∑ v ∈ e, if v ∈ d then 1 else 0 := by
      refine sum_congr rfl fun d _ ↦ ?_
      rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]

/-- Counting ordered pairs through each common vertex, with the diagonal. -/
theorem sum_inter_eq_sum_sq_degree (E : Finset (Finset V)) :
    (∑ e ∈ E, ∑ d ∈ E, (e ∩ d).card) = ∑ v : V, (E.filter fun d ↦ v ∈ d).card ^ 2 := by
  let D (v : V) := (E.filter fun d ↦ v ∈ d).card
  simp_rw [inter_degree]
  calc
    _ = ∑ e ∈ E, ∑ v : V, if v ∈ e then D v else 0 := by
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← sum_filter, sum_const, smul_eq_mul, sq]

/-- Degree-sensitive estimate from the chord bound on covariance. -/
theorem judicious_degree_bound (r : ℕ) (hr : 2 ≤ r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r) :
    let q : ℝ := (((r : ℝ) - 1) / r) ^ r
    ∃ f : V → Fin r, ∀ i : Fin r,
      (1 - q) * E.card - Real.sqrt (((r : ℝ) - 1) * (q * (1 - q) / r) *
        ∑ v : V, ((E.filter fun d ↦ v ∈ d).card : ℝ) ^ 2) ≤
        (E.filter fun e ↦ ∃ v ∈ e, f v = i).card := by
  intro q
  let p := ((r : ℝ) - 1) / r
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  obtain ⟨f, hf⟩ := judicious_cantelli_bound r hr E hE
  refine ⟨f, fun i ↦ le_trans ?_ (hf i)⟩
  apply sub_le_sub_left
  apply Real.sqrt_le_sqrt
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hsum : (∑ v : V, ((E.filter fun d ↦ v ∈ d).card : ℝ) ^ 2) =
      ∑ e ∈ E, ∑ d ∈ E, ((e ∩ d).card : ℝ) := by
    exact_mod_cast (sum_inter_eq_sum_sq_degree E).symm
  rw [hsum, mul_sum]
  refine sum_le_sum fun e he ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun d hd ↦ pair_chord hp hr e d (hE e he) (hE d hd)

private theorem avoid_le (hr : 2 ≤ r) :
    (((r : ℝ) - 1) / r) ^ r ≤ 46 / 125 := by
  have h : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < r := by linarith
  calc
    _ ≤ Real.exp (-(1 : ℝ) / r) ^ r := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) hp.le) ?_ _
      rw [show ((r : ℝ) - 1) / r = -1 / (r : ℝ) + 1 by field_simp; ring]
      exact Real.add_one_le_exp _
    _ = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul, show (r : ℝ) * (-1 / (r : ℝ)) = -1 by field_simp, Real.exp_neg]
    _ ≤ _ := by
      rw [← one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.exp_one_gt_d9]

private theorem avoid_margin (hr : 2 ≤ r) :
    max (3 / 5 : ℝ) ((r : ℝ) / (2 * r - 1)) ≤
      1 - (((r : ℝ) - 1) / r) ^ r - 1 / 32 := by
  have ha := avoid_le hr
  apply max_le
  · linarith
  · by_cases h : r = 2
    · subst r
      norm_num
    · have h3 : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
      refine le_trans (b := (3 / 5 : ℝ)) ?_ (by linarith)
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * r - 1)]
      linarith

/-- For every rank at least four, the margin of the random coloring mean over the
desired fraction dominates the one-sided error term at sparsity factor 18. -/
private theorem rank_margin (r : ℕ) (hr : 4 ≤ r) :
    let q : ℝ := (((r : ℝ) - 1) / r) ^ r
    let u : ℝ := max (15 / 29 : ℝ) ((r : ℝ) / (2 * r - 1))
    0 ≤ 1 - q - u ∧ q * (1 - q) ≤ 18 * (1 - q - u)^2 := by
  by_cases h : 15 ≤ r
  · intro q u
    have hq : q ≤ 46 / 125 := avoid_le (by omega)
    have hr' : (15 : ℝ) ≤ r := by exact_mod_cast h
    have hu : u ≤ 15 / 29 := by
      refine max_le le_rfl ?_
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * r - 1)]
      linarith
    have hm : 1 - 46 / 125 - 15 / 29 ≤ 1 - q - u := by linarith
    have hv : q * (1 - q) ≤ 46 / 125 * (1 - 46 / 125) := by
      nlinarith [sq_nonneg (q - 46 / 125)]
    refine ⟨by linarith, hv.trans ?_⟩
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 46 / 125 - 15 / 29) hm 2
    linarith
  · have hh : r ≤ 14 := by omega
    interval_cases r <;> norm_num [max_def]

private theorem sqrt_error_le {r C m S : ℕ} (hr : 2 ≤ r)
    (hs : C * (r - 1) * S ≤ r * m ^ 2) {q δ : ℝ} (hd : 0 ≤ δ)
    (hv : q * (1 - q) ≤ C * δ ^ 2) :
    Real.sqrt (((r : ℝ) - 1) * (q * (1 - q) / r) * S) ≤ δ * m := by
  have h : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < r := by linarith
  have hs' : (C : ℝ) * ((r : ℝ) - 1) * S ≤ r * (m : ℝ) ^ 2 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ r by omega)]
    exact_mod_cast hs
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ((r : ℝ) - 1) * ((C * δ ^ 2) / r) * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hv hp.le) (by linarith)) (by positivity)
    _ = (C * ((r : ℝ) - 1) * S) * (δ ^ 2 / r) := by ring
    _ ≤ (r * (m : ℝ) ^ 2) * (δ ^ 2 / r) :=
      mul_le_mul_of_nonneg_right hs' (by positivity)
    _ = _ := by field_simp

/-- General sufficient condition for any requested coverage fraction u. -/
theorem judicious_coverage (r : ℕ) (hr : 2 ≤ r) (C : ℕ) (u : ℝ)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r)
    (hs : C * (r - 1) * (∑ v : V, (E.filter fun e ↦ v ∈ e).card ^ 2) ≤ r * E.card ^ 2)
    (hm : let q : ℝ := (((r : ℝ) - 1) / r) ^ r
          0 ≤ 1 - q - u ∧ q * (1 - q) ≤ C * (1 - q - u)^2) :
    ∃ f : V → Fin r, ∀ i : Fin r,
      u * E.card ≤ (E.filter fun e ↦ ∃ v ∈ e, f v = i).card := by
  obtain ⟨f, hf⟩ := judicious_degree_bound r hr E hE
  obtain ⟨hd, hv⟩ := hm
  have hb := sqrt_error_le hr hs hd hv
  push_cast at hb
  refine ⟨f, fun i ↦ le_trans ?_ (hf i)⟩
  linarith only [hb]

/-- A sparse case of the Bollobás–Thomason conjecture. All classes simultaneously
meet at least three fifths of the edges and at least the conjectured number. -/
theorem bollobas_thomason_sparse (r : ℕ) (hr : 2 ≤ r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r)
    (hs : 256 * (r - 1) * (∑ v : V, (E.filter fun e ↦ v ∈ e).card ^ 2) ≤ r * E.card ^ 2) :
    ∃ f : V → Fin r, ∀ i : Fin r,
      max (3 / 5 : ℝ) ((r : ℝ) / (2 * r - 1)) * E.card ≤
        (E.filter fun e ↦ ∃ v ∈ e, f v = i).card := by
  refine judicious_coverage r hr 256 _ E hE hs ?_
  intro q
  have h := avoid_margin hr
  let u := max (3 / 5 : ℝ) ((r : ℝ) / (2 * r - 1))
  have hm : 1 / 32 ≤ 1 - q - u := by unfold q u; linarith
  refine ⟨le_trans (by norm_num : (0 : ℝ) ≤ 1 / 32) hm, ?_⟩
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 32) hm 2
  norm_num only [Nat.cast_ofNat]
  change q * (1 - q) ≤ 256 * (1 - q - u)^2
  nlinarith [sq_nonneg (q - 1 / 2)]

/-- Bollobás–Thomason for every rank at least four under a second-moment
condition on the vertex degrees. The additional fraction is useful above rank 15. -/
theorem bollobas_thomason_degree_squares (r : ℕ) (hr : 4 ≤ r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r)
    (hs : 18 * (r - 1) * (∑ v : V, (E.filter fun e ↦ v ∈ e).card ^ 2) ≤ r * E.card ^ 2) :
    ∃ f : V → Fin r, ∀ i : Fin r,
      max (15 / 29 : ℝ) ((r : ℝ) / (2 * r - 1)) * E.card ≤
        (E.filter fun e ↦ ∃ v ∈ e, f v = i).card := by
  refine judicious_coverage r (by omega) 18 _ E hE hs ?_
  simpa only [Nat.cast_ofNat] using rank_margin r hr

/-- In particular a maximum vertex degree of at most m/(18(r−1)) suffices. -/
theorem bollobas_thomason_max_degree (r : ℕ) (hr : 4 ≤ r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r)
    (hs : ∀ v : V, 18 * (r - 1) * (E.filter fun e ↦ v ∈ e).card ≤ E.card) :
    ∃ f : V → Fin r, ∀ i : Fin r,
      max (15 / 29 : ℝ) ((r : ℝ) / (2 * r - 1)) * E.card ≤
        (E.filter fun e ↦ ∃ v ∈ e, f v = i).card := by
  refine bollobas_thomason_degree_squares r hr E hE ?_
  rw [← sum_inter_eq_sum_sq_degree, mul_sum]
  calc
    _ ≤ ∑ _e ∈ E, r * E.card := by
      refine sum_le_sum fun e he ↦ ?_
      rw [inter_degree, mul_sum, ← hE e he]
      calc
        _ ≤ ∑ _v ∈ e, E.card := by
          refine sum_le_sum fun v _ ↦ ?_
          rw [hE e he]
          exact hs v
        _ = _ := by rw [sum_const, smul_eq_mul]
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

/-- A condition only on the number of ordered intersecting edge pairs, including
the diagonal. -/
theorem bollobas_thomason_intersecting_pairs (r : ℕ) (hr : 4 ≤ r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r)
    (hs : 18 * (r - 1) * (∑ e ∈ E, (E.filter fun d ↦ ¬ Disjoint e d).card) ≤ E.card ^ 2) :
    ∃ f : V → Fin r, ∀ i : Fin r,
      max (15 / 29 : ℝ) ((r : ℝ) / (2 * r - 1)) * E.card ≤
        (E.filter fun e ↦ ∃ v ∈ e, f v = i).card := by
  refine bollobas_thomason_degree_squares r hr E hE ?_
  rw [← sum_inter_eq_sum_sq_degree]
  have hl : (∑ e ∈ E, ∑ d ∈ E, (e ∩ d).card) ≤
      r * ∑ e ∈ E, (E.filter fun d ↦ ¬ Disjoint e d).card := by
    rw [mul_sum]
    refine sum_le_sum fun e he ↦ ?_
    rw [mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun d _ ↦ ?_
    by_cases h : Disjoint e d
    · simp [h, disjoint_iff_inter_eq_empty.mp h]
    · simp only [h, not_false_eq_true, ite_true]
      exact (card_le_card (inter_subset_left : e ∩ d ⊆ e)).trans_eq (hE e he)
  refine le_trans (Nat.mul_le_mul_left _ hl) ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hs

end Arxiv.«2611.13660»
