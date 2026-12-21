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
theorem gateReference : (∀ X : Finset (Fin 4 → ℝ),
    ∀ hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1,
    ∃ σ : Fin X.card ≃ X, tourSum 4 (fun i => (σ i).1) ≤ (1518924509 : ℝ) / 20000000) → True :=
  fun _ => True.intro

end Arxiv.«2603.22010»
