import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.FixedPoints
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

set_option autoImplicit false
namespace Arxiv.«2603.22010»

noncomputable def tourSum (k : ℕ) {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i : Fin n, (√(∑ j, (x i j - x (finRotate n i) j) ^ 2)) ^ k

set_option linter.unusedVariables false in
theorem gateReference : (∀ X : Finset (Fin 5 → ℝ),
    ∀ hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1,
    ∃ σ : Fin X.card ≃ X, tourSum 5 (fun i => (σ i).1) ≤ (33039360303 : ℝ) / 100000000) → True :=
  fun _ => True.intro

end Arxiv.«2603.22010»
