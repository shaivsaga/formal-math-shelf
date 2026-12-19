import FormalConjecturesForMathlib.Dynamics.SymbolicDynamics.BlockComplexity

open Filter
open scoped ENNReal

namespace SymbolicDynamics

variable {α : Type*} {a : ℕ → α} {n c : ℕ}

private def windowAt (a : ℕ → α) (m k : ℕ) : Fin m → α :=
  fun i ↦ a (k + i)

private theorem blockComplexity_eq_encard_range (a : ℕ → α) (m : ℕ) :
    blockComplexity a m = (Set.range (windowAt a m)).encard := by
  unfold blockComplexity
  congr 2
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_range, funext_iff, windowAt]
  exact exists_congr fun k ↦ forall_congr' fun i ↦ eq_comm

/-- The finite values of the block complexity are integers, so strict bounds by
successors can be expressed as weak bounds. -/
theorem blockComplexity_lt_succ_iff :
    blockComplexity a n < ↑(c + 1 : ℕ) ↔ blockComplexity a n ≤ c := by
  constructor
  · intro h
    rw [blockComplexity_eq_encard_range, ← ENat.toENNReal_coe, ENat.toENNReal_lt] at h
    obtain ⟨_, k, hk, _⟩ := Set.encard_le_coe_iff.mp h.le
    rw [hk, ENat.natCast_lt_natCast] at h
    rw [blockComplexity_eq_encard_range, hk, ENat.toENNReal_coe]
    exact_mod_cast Nat.le_of_lt_succ h
  · intro h
    exact h.trans_lt (by exact_mod_cast Nat.lt_succ_self c)

/-- If there are at most `c` blocks of length `n`, then two of the starting
positions in `0, …, c` give equal blocks. -/
theorem exists_eq_block_of_blockComplexity_le (h : blockComplexity a n ≤ c) :
    ∃ i j : ℕ, i < j ∧ j ≤ c ∧ ∀ t : Fin n, a (i + t) = a (j + t) := by
  rw [blockComplexity_eq_encard_range, ← ENat.toENNReal_coe, ENat.toENNReal_le] at h
  have hl : (Set.range (windowAt a n)).encard < {i : ℕ | i < c + 1}.encard := by
    rw [Set.Nat.encard_range]
    exact h.trans_lt (by exact_mod_cast Nat.lt_succ_self c)
  obtain ⟨i, hi, j, hj, hne, he⟩ :=
    Set.exists_ne_map_eq_of_encard_lt_of_maps_to hl (Set.mapsTo_range _ _)
  rcases hne.lt_or_gt with hij | hji
  · exact ⟨i, j, hij, Nat.le_of_lt_succ hj, congrFun he⟩
  · exact ⟨j, i, hji, Nat.le_of_lt_succ hi, congrFun he.symm⟩

/-- If the number of blocks is finite and does not grow at the next length, then
every occurrence of a given block has the same extension by one letter. -/
theorem eq_succ_block_of_blockComplexity_eq
    (h : blockComplexity a (n + 1) = blockComplexity a n) (hfin : blockComplexity a n ≠ ∞)
    {i j : ℕ} (he : ∀ t : Fin n, a (i + t) = a (j + t)) :
    ∀ t : Fin (n + 1), a (i + t) = a (j + t) := by
  let cut (w : Fin (n + 1) → α) : Fin n → α := fun t ↦ w t.castSucc
  have hr : cut '' Set.range (windowAt a (n + 1)) = Set.range (windowAt a n) := by
    rw [← Set.range_comp]
    rfl
  have hf : (Set.range (windowAt a (n + 1))).Finite := by
    rw [← Set.encard_lt_top_iff, lt_top_iff_ne_top, ne_eq]
    rw [← ENat.toENNReal_eq_top, ← blockComplexity_eq_encard_range, h]
    exact hfin
  have hinj : Set.InjOn cut (Set.range (windowAt a (n + 1))) := by
    apply hf.injOn_of_encard_image_eq
    rw [hr, ← ENat.toENNReal_inj, ← blockComplexity_eq_encard_range,
      ← blockComplexity_eq_encard_range, h]
  exact congrFun (hinj (Set.mem_range_self i) (Set.mem_range_self j) (funext he))

/-- On a finite plateau of the complexity function, two equal length-`n` blocks
necessarily start equal infinite tails. -/
theorem eq_tail_of_blockComplexity_eq
    (h : blockComplexity a (n + 1) = blockComplexity a n) (hfin : blockComplexity a n ≠ ∞)
    {i j : ℕ} (he : ∀ t : Fin n, a (i + t) = a (j + t)) :
    ∀ k : ℕ, a (i + k) = a (j + k) := by
  have hshift (k : ℕ) : ∀ t : Fin (n + 1), a (i + k + t) = a (j + k + t) := by
    induction k with
    | zero => simpa using eq_succ_block_of_blockComplexity_eq h hfin he
    | succ k ih =>
      apply eq_succ_block_of_blockComplexity_eq h hfin
      intro t
      simpa only [Fin.val_succ, Nat.succ_add, Nat.add_succ, Nat.add_assoc] using ih t.succ
  intro k
  simpa using hshift k 0

/-- If the complexity does not exceed the block length, some preperiod plus
positive period already fits within that length. -/
theorem exists_period_of_blockComplexity_le (h : blockComplexity a n ≤ n) :
    ∃ N p : ℕ, 0 < p ∧ N + p ≤ n ∧ ∀ k ≥ N, a (k + p) = a k := by
  induction n with
  | zero =>
    have hone := (one_le_blockComplexity a 0).trans h
    simp at hone
  | succ n ih =>
    by_cases hs : blockComplexity a n ≤ n
    · obtain ⟨N, p, hp, hNp, hper⟩ := ih hs
      exact ⟨N, p, hp, Nat.le_succ_of_le hNp, hper⟩
    have hle := (blockComplexity_mono a (Nat.le_succ n)).trans h
    have hn := le_of_not_gt (mt blockComplexity_lt_succ_iff.mp hs)
    have hflat : blockComplexity a (n + 1) = blockComplexity a n :=
      le_antisymm (h.trans hn) (blockComplexity_mono a (Nat.le_succ n))
    obtain ⟨i, j, hij, hj, he⟩ := exists_eq_block_of_blockComplexity_le hle
    have htail := eq_tail_of_blockComplexity_eq hflat (hle.trans_lt (by simp)).ne he
    refine ⟨i, j - i, by omega, by omega, fun k hk ↦ ?_⟩
    convert (htail (k - i)).symm using 2 <;> omega

/-- A preperiod `N` and a positive period `p` bound the number of blocks by
`N + p`, uniformly in the block length. -/
theorem blockComplexity_le_of_period {N p : ℕ} (hp : 0 < p)
    (hper : ∀ k ≥ N, a (k + p) = a k) (n : ℕ) :
    blockComplexity a n ≤ ↑(N + p : ℕ) := by
  have hs : Set.range (windowAt a n) ⊆ windowAt a n '' {i | i < N + p} := by
    rintro _ ⟨k, rfl⟩
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < N + p
      · exact ⟨k, hk, rfl⟩
      have he : windowAt a n k = windowAt a n (k - p) := by
        funext t
        unfold windowAt
        rw [← hper (k - p + t) (by omega), show k - p + t + p = k + t by omega]
      rw [he]
      exact ih (k - p) (by omega)
  rw [blockComplexity_eq_encard_range, ← ENat.toENNReal_coe, ENat.toENNReal_le,
    ← Set.Nat.encard_range]
  exact (Set.encard_le_encard hs).trans (Set.encard_image_le _ _)

/-- Quantitative Morse–Hedlund theorem for a one-sided sequence, with no
finiteness assumption on the alphabet. A window of length at least `c` sees at
most `c` distinct blocks precisely when the preperiod and period can be chosen
with sum at most `c`. -/
theorem blockComplexity_le_iff_exists_period (hc : c ≤ n) :
    blockComplexity a n ≤ c ↔
      ∃ N p : ℕ, 0 < p ∧ N + p ≤ c ∧ ∀ k ≥ N, a (k + p) = a k := by
  constructor
  · intro h
    exact exists_period_of_blockComplexity_le ((blockComplexity_mono a hc).trans h)
  · rintro ⟨N, p, hp, hNp, hper⟩
    exact (blockComplexity_le_of_period hp hper n).trans (by exact_mod_cast hNp)

/-- One-sided Morse–Hedlund theorem. -/
theorem morse_hedlund :
    IsEventuallyPeriodic a ↔ ∃ n, 0 < n ∧ blockComplexity a n ≤ n := by
  refine ⟨IsEventuallyPeriodic.exists_blockComplexity_le, ?_⟩
  rintro ⟨n, _, h⟩
  obtain ⟨N, p, hp, _, hper⟩ := exists_period_of_blockComplexity_le h
  exact ⟨p, hp, eventually_atTop.mpr ⟨N, hper⟩⟩

/-- The usual linear lower bound for the complexity of a sequence without a
periodic tail. -/
theorem succ_le_blockComplexity (h : ¬IsEventuallyPeriodic a) (n : ℕ) :
    ↑(n + 1 : ℕ) ≤ blockComplexity a n := by
  by_contra! hlt
  obtain ⟨N, p, hp, _, hper⟩ :=
    exists_period_of_blockComplexity_le (blockComplexity_lt_succ_iff.mp hlt)
  exact h ⟨p, hp, eventually_atTop.mpr ⟨N, hper⟩⟩

/-- On any finite plateau the common complexity equals the minimum possible
sum of a preperiod and a positive period. -/
theorem isLeast_periodSum_of_plateau
    (h : blockComplexity a (n + 1) = blockComplexity a n) (hc : blockComplexity a n = c) :
    IsLeast {l : ℕ | ∃ N p : ℕ, 0 < p ∧ N + p = l ∧ ∀ k ≥ N, a (k + p) = a k} c := by
  have hmin (N p : ℕ) (hp : 0 < p) (hper : ∀ k ≥ N, a (k + p) = a k) : c ≤ N + p := by
    have hle := blockComplexity_le_of_period hp hper n
    rw [hc] at hle
    exact_mod_cast hle
  constructor
  · obtain ⟨i, j, hij, hj, he⟩ := exists_eq_block_of_blockComplexity_le hc.le
    have htail := eq_tail_of_blockComplexity_eq h (by simp [hc]) he
    have hper : ∀ k ≥ i, a (k + (j - i)) = a k := by
      intro k hk
      convert (htail (k - i)).symm using 2 <;> omega
    exact ⟨i, j - i, by omega, le_antisymm (by omega) (hmin i (j - i) (by omega) hper), hper⟩
  · rintro _ ⟨N, p, hp, rfl, hper⟩
    exact hmin N p hp hper

/-- At each length the complexity is at least the smaller of the length plus
one and the minimum sum of a preperiod and a positive period. -/
theorem min_le_blockComplexity
    (h : IsLeast {l : ℕ | ∃ N p : ℕ, 0 < p ∧ N + p = l ∧ ∀ k ≥ N, a (k + p) = a k} c)
    (n : ℕ) : ↑(min c (n + 1) : ℕ) ≤ blockComplexity a n := by
  by_contra! hlt
  cases hm : min c (n + 1) with
  | zero => simp [hm] at hlt
  | succ k =>
    rw [hm] at hlt
    obtain ⟨M, q, hq, hMq, hper⟩ :=
      (blockComplexity_le_iff_exists_period (show k ≤ n by omega)).mp
        (blockComplexity_lt_succ_iff.mp hlt)
    have := h.2 (show M + q ∈ _ from ⟨M, q, hq, rfl, hper⟩)
    omega

/-- A minimum preperiod plus period `c` forces the complexity to equal `c`
already at length `c - 1`, and at every greater length. -/
theorem blockComplexity_eq_of_isLeast_periodSum
    (h : IsLeast {l : ℕ | ∃ N p : ℕ, 0 < p ∧ N + p = l ∧ ∀ k ≥ N, a (k + p) = a k} c)
    (hn : c ≤ n + 1) : blockComplexity a n = c := by
  have hl := min_le_blockComplexity h n
  rw [min_eq_left hn] at hl
  obtain ⟨N, p, hp, rfl, hper⟩ := h.1
  exact le_antisymm (blockComplexity_le_of_period hp hper n) hl

/-- The minimum sum of preperiod and positive period is exactly the stable block
complexity, which is attained by length `c - 1`. -/
theorem isLeast_preperiod_add_period_iff :
    IsLeast {l : ℕ | ∃ N p : ℕ, 0 < p ∧ N + p = l ∧ ∀ k ≥ N, a (k + p) = a k} c ↔
      ∀ n : ℕ, c ≤ n + 1 → blockComplexity a n = c := by
  constructor
  · exact fun h _ hn ↦ blockComplexity_eq_of_isLeast_periodSum h hn
  · intro h
    exact isLeast_periodSum_of_plateau ((h (c + 1) (by omega)).trans (h c (by omega)).symm)
      (h c (by omega))

end SymbolicDynamics
