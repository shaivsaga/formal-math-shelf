import Round34
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The asymptotic problem is equivalent to exact weighted bisection

A strict gap at integral weights would persist in arbitrarily large blow-ups.
Compactness first turns the absence of a gap into attainment, then extends the
result to nonnegative real weights. The converse uses two-sided rounding.
-/

namespace Game7.Round4

open Arxiv.«2611.07082» Game7.Round3 Filter
open scoped Classical Topology

variable {k : ℕ}

private def asymptotic (b : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ (b + ε) * n ^ 2 ∧
      (innerEdges G Aᶜ : ℝ) ≤ (b + ε) * n ^ 2

private def meets (G : SimpleGraph (Fin k)) (b : ℝ) (w x : Fin k → ℝ) : Prop :=
  0 ≤ x ∧ x ≤ w ∧ 2 * (∑ i, x i) = (∑ i, w i) ∧
    edgeSum G x ≤ b * (∑ i, w i) ^ 2 ∧ edgeSum G (w - x) ≤ b * (∑ i, w i) ^ 2

private lemma total_continuous : Continuous (fun x : Fin k → ℝ => ∑ i, x i) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

private lemma cost_continuous (G : SimpleGraph (Fin k)) :
    Continuous (edgeSum G : (Fin k → ℝ) → ℝ) := by
  refine continuous_finsetSum G.edgeFinset (f := fun e (x : Fin k → ℝ) => (e.map x).mul) ?_
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [Sym2.map_mk, Sym2.mul_mk]
    exact (continuous_apply i).mul (continuous_apply j)

private lemma cost_origin (G : SimpleGraph (Fin k)) : edgeSum G (0 : Fin k → ℝ) = 0 := by
  unfold edgeSum
  refine Finset.sum_eq_zero ?_
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j => simp

/-- Integral weights suffice to transfer a strict obstruction. Since the
cost attains its minimum on the box section, this yields a cut at b itself. -/
private lemma integer_weights {b : ℝ} (h : asymptotic b) (G : SimpleGraph (Fin k))
    (hG : G.CliqueFree 4) (a : Fin k → ℕ) :
    ∃ x : Fin k → ℝ, meets G b (fun i => (a i : ℝ)) x := by
  let W := ∑ i, a i
  let w := fun i => (a i : ℝ)
  have hw : (∑ i, w i) = (W : ℝ) := by simp [W, w]
  rcases W.eq_zero_or_pos with h0 | hW
  · have hae (i : Fin k) : a i = 0 := by
      have hi : a i ≤ W := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hw0 : (fun i => (a i : ℝ)) = 0 := by funext i; simp [hae]
    rw [hw0]
    exact ⟨0, by simp [meets, cost_origin]⟩
  let S := Set.Icc (0 : Fin k → ℝ) w ∩ {x : Fin k → ℝ | 2 * (∑ i, x i) = (W : ℝ)}
  have hc : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_const.mul total_continuous) continuous_const)
  have hn : S.Nonempty := by
    refine ⟨fun i => (1 / 2 : ℝ) * w i, ⟨?_, ?_⟩, ?_⟩
    · exact fun i => mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Nat.cast_nonneg _)
    · exact fun i => mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)
    · change 2 * (∑ i, (1 / 2 : ℝ) * w i) = (W : ℝ)
      rw [← Finset.mul_sum, hw]
      ring
  let f := fun x : Fin k → ℝ => max (edgeSum G x) (edgeSum G (w - x))
  have hf : Continuous f := (cost_continuous G).max
    ((cost_continuous G).comp (continuous_const.sub continuous_id))
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  have hle : f x ≤ b * (W : ℝ) ^ 2 := by
    by_contra! hlt
    have hp : 0 < (W : ℝ) ^ 2 := by positivity
    have hbc := (lt_div_iff₀ hp).mpr hlt
    refine weighted_obstruction G a (show ∑ i, a i = W from rfl) hW hG b
      (f x / (W : ℝ) ^ 2) hbc ?_ h
    intro y hy hy'
    rw [div_mul_cancel₀ _ hp.ne']
    exact hmin (show y ∈ S from ⟨⟨fun i => (hy i).1, fun i => (hy i).2⟩, hy'⟩)
  change ∃ x, meets G b w x
  refine ⟨x, hx.1.1, hx.1.2, ?_, ?_, ?_⟩
  · exact hx.2.trans hw.symm
  · rw [hw]
    exact (le_max_left _ _).trans hle
  · rw [hw]
    exact (le_max_right _ _).trans hle

private lemma extension_scale (G : SimpleGraph (Fin k)) (r : ℝ) (x : Fin k → ℝ) :
    edgeSum G (r • x) = r ^ 2 * edgeSum G x := by
  unfold edgeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [Sym2.map_mk, Sym2.mul_mk, Pi.smul_apply, smul_eq_mul]
    ring

private lemma scale_meets {G : SimpleGraph (Fin k)} {b : ℝ} {w x : Fin k → ℝ}
    (hx : meets G b w x) {r : ℝ} (hr : 0 ≤ r) : meets G b (r • w) (r • x) := by
  obtain ⟨h0, h1, hm, ha, hc⟩ := hx
  have hsum (y : Fin k → ℝ) : (∑ i, (r • y) i) = r * (∑ i, y i) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine ⟨fun i => mul_nonneg hr (h0 i), fun i => mul_le_mul_of_nonneg_left (h1 i) hr, ?_, ?_, ?_⟩
  · rw [hsum, hsum, ← hm]
    ring
  · rw [hsum, extension_scale]
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg r)]
  · rw [← smul_sub, hsum, extension_scale]
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg r)]

private lemma closed_meets (G : SimpleGraph (Fin k)) (b : ℝ) :
    IsClosed {p : (Fin k → ℝ) × (Fin k → ℝ) | meets G b p.1 p.2} := by
  have ht : Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) => b * (∑ i, p.1 i) ^ 2) :=
    continuous_const.mul ((total_continuous.comp continuous_fst).pow 2)
  have hc := cost_continuous G
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      ((isClosed_eq (continuous_const.mul (total_continuous.comp continuous_snd))
        (total_continuous.comp continuous_fst)).inter
        ((isClosed_le (hc.comp continuous_snd) ht).inter
          (isClosed_le (hc.comp (continuous_fst.sub continuous_snd)) ht))))

/-- Scale down integer solutions for the coordinatewise floor approximations.
Both the weights and the cuts lie in the same fixed compact box. -/
private lemma real_weights {b : ℝ} (h : asymptotic b) (G : SimpleGraph (Fin k))
    (hG : G.CliqueFree 4) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ x : Fin k → ℝ, meets G b w x := by
  let box := Set.Icc (0 : Fin k → ℝ) w
  let K := (box ×ˢ box) ∩ {p : (Fin k → ℝ) × (Fin k → ℝ) | meets G b p.1 p.2}
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right (closed_meets G b)
  have hclosed : IsClosed (Prod.fst '' K) := (hc.image continuous_fst).isClosed
  let approx := fun (t : ℝ) i => (⌊w i * t⌋₊ : ℝ) / t
  have ht : Tendsto approx atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun i => tendsto_nat_floor_mul_div_atTop (hw i)
  have hmem : w ∈ Prod.fst '' K := by
    refine hclosed.mem_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht'
    have hp : 0 < t := zero_lt_one.trans_le ht'
    let a := fun i => ⌊w i * t⌋₊
    obtain ⟨x, hx⟩ := integer_weights h G hG a
    have he : t⁻¹ • (fun i => (a i : ℝ)) = approx t := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, approx, a, div_eq_mul_inv, mul_comm]
    have hx' := scale_meets hx (inv_nonneg.mpr hp.le)
    rw [he] at hx'
    have hv : approx t ≤ w := fun i =>
      (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (hw i) hp.le))
    exact ⟨(approx t, t⁻¹ • x), ⟨⟨⟨hx'.1.trans hx'.2.1, hv⟩,
      hx'.1, hx'.2.1.trans hv⟩, hx'⟩, rfl⟩
  obtain ⟨⟨v, x⟩, hv, he⟩ := hmem
  change v = w at he
  subst v
  exact ⟨x, hv.2⟩

/-- For any coefficient b, the asymptotic statement for finite K₄-free graphs
is equivalent to an exact fractional statement on every real-weighted base.
In particular the weighted problem needs no error term or lower size cutoff. -/
theorem k4_free_asymptotic_iff_weighted (b : ℝ) :
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (b + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (b + ε) * n ^ 2) ↔
    (∀ (k : ℕ) (H : SimpleGraph (Fin k)), H.CliqueFree 4 →
      ∀ w : Fin k → ℝ, (∀ i, 0 ≤ w i) →
        ∃ x : Fin k → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧
          2 * (∑ i, x i) = (∑ i, w i) ∧
          edgeSum H x ≤ b * (∑ i, w i) ^ 2 ∧
          edgeSum H (fun i => w i - x i) ≤ b * (∑ i, w i) ^ 2) := by
  constructor
  · intro h k H hH w hw
    obtain ⟨x, h0, h1, hx⟩ := real_weights h H hH w hw
    exact ⟨x, fun i => ⟨h0 i, h1 i⟩, hx⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn G hG => ?_⟩
    obtain ⟨x, hx, hs, ha, hc⟩ := h n G hG (fun _ => 1) (fun _ => zero_le_one)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs ha hc
    obtain ⟨A, hb, hA, hB⟩ := fractional_bisection_round n G x hx hs
    have ht : (1 : ℝ) < n * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
    have hk : (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show (n - 1) / 2 ≤ n by omega)
    have he : b * n ^ 2 + (((n - 1) / 2 : ℕ) : ℝ) ≤ (b + ε) * n ^ 2 := by
      linarith only [hk, mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n)]
    exact ⟨A, hb, hA.trans ((add_le_add_left ha _).trans he), hB.trans ((add_le_add_left hc _).trans he)⟩

end Game7.Round4
