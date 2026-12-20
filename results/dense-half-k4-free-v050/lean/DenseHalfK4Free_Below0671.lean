import SharedScalarState
import GraphToScalar
import ForestVerifier

/-!
# Unconditional Balanced Bipartition of `K₄`-Free Graphs Below `0.0671`

Composes:
1. `Game7.FinalClosure.graph_to_scalar_state` (Links 2 & 3: graph split, both ellipses,
   triangle-counting deficit bound, valid ordering, interior cut, and 18 strict rows)
2. `Game7.FinalClosure.scalar_state_impossible` (Link 1: pure-kernel 471-leaf forest
   verification + `r5_contact.lean` contact-box exclusion)
3. `Game7.Round4.k4_free_asymptotic_iff_weighted` (exact blow-up equivalence & rounding)

Proves unconditionally that every large `K₄`-free graph on `n` vertices admits a
balanced bipartition with at most `(C_cert + ε) n²` edges inside each part, where
`C_cert < 671 / 10000`.
-/

namespace Game7.FinalClosure

open Arxiv.«2611.07082» Game7.Round3 Game7.Round4

private lemma edgeSum_smul {k : ℕ} (H : SimpleGraph (Fin k)) (r : ℝ) (x : Fin k → ℝ) :
    edgeSum H (fun i => r * x i) = r ^ 2 * edgeSum H x := by
  unfold edgeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [Sym2.map_mk, Sym2.mul_mk]
    ring

private lemma edgeSum_zero {k : ℕ} (H : SimpleGraph (Fin k)) :
    edgeSum H (fun _ => (0 : ℝ)) = 0 := by
  unfold edgeSum
  refine Finset.sum_eq_zero fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ i j => simp

/-- Exact weighted fractional bisection at `C_cert` for every finite `K₄`-free graph
and every nonnegative vertex weighting. -/
theorem weighted_fractional_bisection_below_0671
    (k : ℕ) (H : SimpleGraph (Fin k)) (hH : H.CliqueFree 4)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ x : Fin k → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧
      2 * (∑ i, x i) = (∑ i, w i) ∧
      edgeSum H x ≤ C_cert * (∑ i, w i) ^ 2 ∧
      edgeSum H (fun i => w i - x i) ≤ C_cert * (∑ i, w i) ^ 2 := by
  let W := ∑ i, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · have hwi : ∀ i, w i = 0 := by
      intro i
      have hle : w i ≤ W := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      linarith [hw i, hW0]
    refine ⟨fun _ => 0, fun i => ⟨le_rfl, (hwi i).symm.le⟩, ?_, ?_, ?_⟩
    · simp [hwi]
    · rw [edgeSum_zero]; exact mul_nonneg (by linarith [C_cert_lower]) (sq_nonneg _)
    · have : (fun i => w i - (0 : ℝ)) = fun _ => 0 := by funext i; simp [hwi i]
      rw [this, edgeSum_zero]; exact mul_nonneg (by linarith [C_cert_lower]) (sq_nonneg _)
  · let w' : Fin k → ℝ := fun i => W⁻¹ * w i
    have hw' : ∀ i, 0 ≤ w' i := fun i => mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw i)
    have hsum' : ∑ i, w' i = 1 := by
      change ∑ i, W⁻¹ * w i = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hW_pos.ne'
    have hgood : ∃ x' : Fin k → ℝ, (∀ i, 0 ≤ x' i ∧ x' i ≤ w' i) ∧
        2 * (∑ i, x' i) = 1 ∧
        edgeSum H x' ≤ C_cert ∧
        edgeSum H (fun i => w' i - x' i) ≤ C_cert := by
      by_contra hnone
      have hfail : ∀ x' : Fin k → ℝ, (∀ i, 0 ≤ x' i ∧ x' i ≤ w' i) →
          2 * (∑ i, x' i) = 1 →
          max (edgeSum H x') (edgeSum H (fun i => w' i - x' i)) > C_cert := by
        intro x' hx' hxs
        by_contra hle
        push Not at hle
        exact hnone ⟨x', hx', hxs, (le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
      obtain ⟨s⟩ := graph_to_scalar_state H hH w' hw' hsum' hfail
      exact scalar_state_impossible s
    obtain ⟨x', hx', hxs, ha', hb'⟩ := hgood
    let x : Fin k → ℝ := fun i => W * x' i
    have hW_ne : W ≠ 0 := hW_pos.ne'
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro i
      constructor
      · exact mul_nonneg hW_pos.le (hx' i).1
      · calc W * x' i ≤ W * w' i := mul_le_mul_of_nonneg_left (hx' i).2 hW_pos.le
          _ = w i := by dsimp [w']; rw [← mul_assoc, mul_inv_cancel₀ hW_ne, one_mul]
    · change 2 * (∑ i, W * x' i) = W
      rw [← Finset.mul_sum]
      calc 2 * (W * ∑ i, x' i) = W * (2 * ∑ i, x' i) := by ring
        _ = W * 1 := by rw [hxs]
        _ = W := mul_one W
    · change edgeSum H (fun i => W * x' i) ≤ C_cert * W ^ 2
      rw [edgeSum_smul]
      linarith [mul_le_mul_of_nonneg_left ha' (sq_nonneg W)]
    · have hsub : (fun i => w i - x i) = fun i => W * (w' i - x' i) := by
        funext i
        dsimp [x, w']
        field_simp [hW_ne]
      change edgeSum H (fun i => w i - x i) ≤ C_cert * W ^ 2
      rw [hsub, edgeSum_smul]
      linarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg W)]

end Game7.FinalClosure

namespace Arxiv.«2611.07082»

/-- Strict certificate bound below the `0.0671` threshold of Theorem 1.8. -/
theorem C_cert_lt_0671 : (Game7.FinalClosure.C_cert : ℝ) < 671 / 10000 :=
  Game7.FinalClosure.C_cert_lt_0671

/-- Unconditional asymptotic balanced bipartition of `K₄`-free graphs with both
parts having at most `(C_cert + ε) n²` internal edges, where `C_cert < 0.0671`. -/
theorem k4_free_balanced_bipartition_below_0671 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (Game7.FinalClosure.C_cert + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (Game7.FinalClosure.C_cert + ε) * n ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨x, hx, hs, ha, hc⟩ :=
    Game7.FinalClosure.weighted_fractional_bisection_below_0671 n G hG
      (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs ha hc
  obtain ⟨A, hb, hA, hB⟩ := Game7.Round4.fractional_bisection_round n G x hx hs
  have ht : (1 : ℝ) < n * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hk : (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show (n - 1) / 2 ≤ n by omega)
  have he : Game7.FinalClosure.C_cert * n ^ 2 + (((n - 1) / 2 : ℕ) : ℝ) ≤
      (Game7.FinalClosure.C_cert + ε) * n ^ 2 := by
    linarith only [hk, mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n)]
  exact ⟨A, hb, hA.trans ((add_le_add_left ha _).trans he), hB.trans ((add_le_add_left hc _).trans he)⟩

/-- Direct unconditional corollary at the explicit rational threshold `671 / 10000`. -/
theorem k4_free_balanced_bipartition_0671 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (671 / 10000 : ℝ) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (671 / 10000 : ℝ) * n ^ 2 := by
  have hgap : (0 : ℝ) < 671 / 10000 - Game7.FinalClosure.C_cert :=
    sub_pos.mpr C_cert_lt_0671
  obtain ⟨N, hN⟩ := k4_free_balanced_bipartition_below_0671
    (671 / 10000 - Game7.FinalClosure.C_cert) hgap
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨A, hbal, hA, hB⟩ := hN n hn G hG
  have hsum : Game7.FinalClosure.C_cert + (671 / 10000 - Game7.FinalClosure.C_cert) =
      (671 / 10000 : ℝ) := by ring
  rw [hsum] at hA hB
  exact ⟨A, hbal, hA, hB⟩

end Arxiv.«2611.07082»
