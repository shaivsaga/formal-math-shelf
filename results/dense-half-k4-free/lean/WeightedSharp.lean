import NeighborhoodBound

namespace Game7.Round4

open Arxiv.«2611.07082» Game7.Round3
open scoped Classical

/-- The three-part price used by the proposed interpolation cut.  The three
coordinates are the fractions taken from the independent part P, the residual
part R, and the outside part Y. -/
private def threePartPrice (z u v s t α β γ : ℝ) : ℝ :=
  γ ^ 2 * z + α * γ * u + β * γ * v + β ^ 2 * s + α * β * t

/-- At the scalar equality point from the 2/27 proof, putting all of P on one
side, all of R on the other side, and half of Y on each side has mass 1/2 and
cost 5/108 on both sides. -/
theorem tight_profile_cut :
    let a : ℝ := 1 / 3
    let b : ℝ := 1 / 3
    let c : ℝ := 1 / 3
    let z : ℝ := 1 / 27
    let u : ℝ := 2 / 27
    let v : ℝ := 2 / 27
    let s : ℝ := 0
    let t : ℝ := 1 / 9
    let α : ℝ := 1
    let β : ℝ := 0
    let γ : ℝ := 1 / 2
    α * a + β * b + γ * c = 1 / 2 ∧
      threePartPrice z u v s t α β γ = 5 / 108 ∧
      threePartPrice z v u s t β α γ = 5 / 108 ∧
      (5 / 108 : ℝ) < 2 / 27 ∧ (5 / 108 : ℝ) < 11 / 150 := by
  norm_num [threePartPrice]

/-- The local witness leaves a strict 1/36 gap below 2/27. -/
theorem tight_profile_gap :
    (2 / 27 : ℝ) - 5 / 108 = 1 / 36 := by
  norm_num

end Game7.Round4
