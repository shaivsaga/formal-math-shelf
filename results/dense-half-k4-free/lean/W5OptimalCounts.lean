import W5Extremal

namespace Game7.Round3

/-- Ordered counts in the five rim fibers, then in the apex. -/
def hasCounts (x : Fin 6 → ℝ) (a b c d e f : ℝ) : Prop :=
  x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ x 3 = d ∧ x 4 = e ∧ x 5 = f

/-- The two apex cuts, and five rotations of each of two complementary rim cuts. -/
def optimalCounts (m : ℝ) (x : Fin 6 → ℝ) : Prop :=
  let t := 10 * m
  let h := 5 * m
  let u := 32 * m
  hasCounts x 0 0 0 0 0 (57 * m) ∨ hasCounts x t t t t t (7 * m) ∨
  hasCounts x h 0 t 0 t u ∨ hasCounts x t h 0 t 0 u ∨ hasCounts x 0 t h 0 t u ∨
  hasCounts x t 0 t h 0 u ∨ hasCounts x 0 t 0 t h u ∨
  hasCounts x h t 0 t 0 u ∨ hasCounts x 0 h t 0 t u ∨ hasCounts x t 0 h t 0 u ∨
  hasCounts x 0 t 0 h t u ∨ hasCounts x t 0 t 0 h u

private lemma four_zero {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : a + b + c + d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma wheel_middle {m : ℝ} {x : Fin 6 → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ w5Weight m i)
    (hs : rimMass x = 25 * m) (ha : x 5 = 32 * m) (he : cycleQ x = 50 * m ^ 2) :
    optimalCounts m x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  simp [w5Weight] at h0 h1 h2 h3 h4
  unfold rimMass at hs
  unfold cycleQ at he
  have hm : 10 * m * (x 0 + x 1 + x 2 + x 3 + x 4) = 250 * m ^ 2 := by rw [hs]; ring
  -- Equality forces all four nonnegative summands from the rim bound to vanish.
  -- Splitting each product at zero leaves only linear constraints.
  rcases le_total (x 1 + x 4) (10 * m) with h | h
  · have hz := four_zero
      (mul_nonneg (sub_nonneg.mpr h0.2) (sub_nonneg.mpr h))
      (mul_nonneg (sub_nonneg.mpr h2.2) (sub_nonneg.mpr h3.2))
      (mul_nonneg h1.1 h2.1) (mul_nonneg h3.1 h4.1) (by linarith only [he, hm])
    simp only [mul_eq_zero] at hz
    clear he hm hx h
    unfold optimalCounts hasCounts
    rcases hz with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> grind -ring
  · have hz := four_zero
      (mul_nonneg h0.1 (sub_nonneg.mpr h))
      (mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.2))
      (mul_nonneg (sub_nonneg.mpr h3.2) (sub_nonneg.mpr h4.2))
      (mul_nonneg h2.1 h3.1) (by linarith only [he, hm])
    simp only [mul_eq_zero] at hz
    clear he hm hx h
    unfold optimalCounts hasCounts
    rcases hz with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> grind -ring

/-- For every positive real scale, these are precisely the minimizing profiles. -/
theorem w5_optimal_counts :
    ∀ (m : ℝ) (x : Fin 6 → ℝ), 0 < m → (∀ i, 0 ≤ x i ∧ x i ≤ w5Weight m i) →
      (∑ i, x i) = 57 * m →
      (max (w5Q x) (w5Q (w5Weight m - x)) = 850 * m ^ 2 ↔ optimalCounts m x) := by
  intro m x hm hx hsum
  constructor
  · intro heq
    have hg := w5_quadratic_gap m x hm.le hx hsum
    rw [heq] at hg
    have hdist : min (min (rimMass x) (50 * m - rimMass x)) |rimMass x - 25 * m| ≤ 0 := by
      by_contra! h
      have hp := mul_pos (by positivity : 0 < 21 / 2 * m) h
      exact (not_le_of_gt (lt_add_of_pos_right _ hp)) hg
    have hs : rimMass x + x 5 = 57 * m := by
      simpa [Fin.sum_univ_succ, rimMass, add_assoc] using hsum
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    simp [w5Weight] at h0 h1 h2 h3 h4
    rcases min_le_iff.mp hdist with h | h
    · unfold rimMass at h hs
      rcases min_le_iff.mp h with h | h
      · left
        unfold hasCounts
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2, h3, h4, h, hs]
      · right
        left
        unfold hasCounts
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2, h3, h4, h, hs]
    · have hr := sub_eq_zero.mp (abs_nonpos_iff.mp h)
      have ha : x 5 = 32 * m := by linarith only [hr, hs]
      have he := (le_max_left _ _).trans_eq heq
      rw [w5Q, hr, ha] at he
      have hl := cycleQ_lower (10 * m) x (fun i hi => by simpa [w5Weight, hi] using hx i)
      rw [hr] at hl
      exact wheel_middle hx hr ha (by linarith only [he, hl])
  · intro opt
    apply le_antisymm _ (w5_quadratic_lower m x hm.le hx hsum)
    unfold optimalCounts hasCounts at opt
    rcases opt with h | h | h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h <;>
      simp [w5Q, cycleQ, rimMass, w5Weight, h0, h1, h2, h3, h4, h5] <;>
      constructor <;> nlinarith [sq_nonneg m]

end Game7.Round3
