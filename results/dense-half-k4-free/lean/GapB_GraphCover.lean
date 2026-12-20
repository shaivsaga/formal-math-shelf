import NeighborhoodBound
import Mathlib.Tactic.FieldSimp

/-!
# Gap B: the corrected threshold interface

This file records the part of the graph-to-scalar reduction that is forced by
the corrected threshold.  The finite row-cover replay is deliberately kept as
a separate obligation.  In particular, no theorem below treats the row-cover
data as a graph theorem.
-/

namespace Game7.Round5

open Arxiv.«2611.07082» Game7.Round3 Game7.Round4
open scoped Classical

noncomputable def C_cert : ℝ :=
  67098629737746009803239156131623043189237364878660144933366052327035560033 /
    10 ^ 75

theorem C_cert_lower : (67 : ℝ) / 1000 ≤ C_cert := by
  norm_num [C_cert]

theorem C_cert_upper : C_cert < (671 : ℝ) / 10000 := by
  norm_num [C_cert]

theorem C_cert_four_gt_quarter : (1 : ℝ) / 4 < 4 * C_cert := by
  have h := C_cert_lower
  nlinarith

/- The numerical implication used to rule out an independent maximum
   neighborhood.  Here `e` is the weighted edge mass inside that neighborhood,
   `z` is the normalized exterior edge mass, and `δ` is the exterior degree
   deficit. -/
theorem neighborhood_edge_positive
    {C p d c eta z delta e : ℝ}
    (hC : (67 : ℝ) / 1000 ≤ C)
    (hp : 4 * C < p)
    (hc : 0 ≤ c) (hdc : d * c ≤ 1 / 4)
    (hz : 0 ≤ z) (hdelta : 0 ≤ delta)
    (hrepresentation : p = d * c + d ^ 2 / 4 - eta - c ^ 2 * z - c * delta)
    (he : e = d ^ 2 / 4 - eta) :
    0 < e := by
  have hgap : (1 : ℝ) / 4 < 4 * C := by
    nlinarith
  have hrewrite : p = d * c + e - c ^ 2 * z - c * delta := by
    rw [he]
    linarith
  have hlower : 4 * C - d * c ≤ e := by
    rw [hrewrite] at hp
    have hz' : 0 ≤ c ^ 2 * z := mul_nonneg (sq_nonneg c) hz
    have hd' : 0 ≤ c * delta := mul_nonneg hc hdelta
    linarith
  linarith

theorem independent_neighborhood_contradiction
    {C p d c eta z delta e : ℝ}
    (hC : (67 : ℝ) / 1000 ≤ C)
    (hp : 4 * C < p)
    (hc : 0 ≤ c) (hdc : d * c ≤ 1 / 4)
    (hz : 0 ≤ z) (hdelta : 0 ≤ delta)
    (hrepresentation : p = d * c + d ^ 2 / 4 - eta - c ^ 2 * z - c * delta)
    (he : e = d ^ 2 / 4 - eta)
    (hindependent : e = 0) : False := by
  have hpos := neighborhood_edge_positive hC hp hc hdc hz hdelta hrepresentation he
  linarith

/- The already formalized (2/27) theorem gives the sharp-cut branch at the
   larger threshold.  This lemma is included to make the remaining numerical
   gap explicit and machine-checkable. -/
theorem first_branch_of_two27
    {C : ℝ} (hC : (2 : ℝ) / 27 ≤ C)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) :
    ∃ x : Fin n → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧
      2 * (∑ i, x i) = 1 ∧
      edgeSum G x ≤ C ∧
      edgeSum G (fun i => w i - x i) ≤ C := by
  obtain ⟨x, hx, hmass, hleft, hright⟩ :=
    Game7.Round4.weighted_fractional_bisection_2_27 n G hG w hw
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · simpa [hsum] using hmass
  · exact hleft.trans (by nlinarith [hC])
  · exact hright.trans (by nlinarith [hC])

theorem threshold_gap : C_cert < (2 : ℝ) / 27 := by
  norm_num [C_cert]

end Game7.Round5
