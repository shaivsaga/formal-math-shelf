import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt


set_option autoImplicit false

namespace Arxiv.«2603.22010»

noncomputable def tourSum (k : ℕ) {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i : Fin n, (√(∑ j, (x i j - x (finRotate n i) j) ^ 2)) ^ k

abbrev Point3 := Fin 3 → ℝ

/- Standalone statement of bollobas_meir_three_of_card_le_five. -/
set_option linter.unusedVariables false in
theorem gateReference : (∀ X : Finset Point3,
    ∀ hX : ∀ x ∈ X, ∀ i : Fin 3, x i ∈ Set.Icc 0 1,
    ∀ hcard : X.card ≤ 5,
    ∃ σ : Fin X.card ≃ X, tourSum 3 (fun i => (σ i).1) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2)) → True :=
  fun _ => True.intro

end Arxiv.«2603.22010»
