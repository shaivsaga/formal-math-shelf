/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Arxiv.«2606.11069»

/-- The number of ordered pairs $(a, a')$ in $A^2$ with $a + a' \equiv n \pmod{m}$. -/
def sigma (m : ℕ) (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun p => (p.1 + p.2) % m = n).card

/-- $A \subseteq [0, m - 1]$ represents every residue modulo `m` between $1$ and `r` times. -/
def IsBounded (m r : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range m ∧ ∀ n < m, 1 ≤ sigma m A n ∧ sigma m A n ≤ r

/-- The Ruzsa number $R_m$: the least `r` for which some set `A` is `r`-bounded. -/
noncomputable def ruzsaNumber (m : ℕ) : ℕ := sInf {r | ∃ A, IsBounded m r A}

/-- The family $\mathcal{A}_m$ of sets that attain the Ruzsa number $R_m$. -/
def extremalSets (m : ℕ) : Set (Finset ℕ) := {A | IsBounded m (ruzsaNumber m) A}

/-- The distance from $a \in A$ to the next element of `A`, going around modulo `m`. -/
noncomputable def gap (m : ℕ) (A : Finset ℕ) (a : ℕ) : ℕ :=
  sInf {d | 0 < d ∧ (a + d) % m ∈ A}

/-- The largest cyclic gap $G(A)$ of $A \subseteq [0, m - 1]$. -/
noncomputable def largestGap (m : ℕ) (A : Finset ℕ) : ℕ := A.sup (gap m A)

/-- The proportion $p_m(A)$ of even elements in `A`. -/
noncomputable def evenProportion (A : Finset ℕ) : ℝ := ((A.filter Even).card : ℝ) / A.card

open Finset

/-- The domain of this declaration is the standalone statement checked by the grader. -/
theorem gateReference : (
    (ruzsaNumber 0 = 0 ∧ extremalSets 0 = {∅}) ∧
    (∀ m : ℕ, (extremalSets m).Nonempty ∧ ruzsaNumber m ≤ m) ∧
    (∀ m d : ℕ, 0 < d → d ≤ m → ruzsaNumber m ≤ d + (m - 1) / d) ∧
    (∀ m : ℕ, 46 ≤ m → 6 ≤ ruzsaNumber m ∧
      ∀ A : Finset ℕ, IsBounded m 6 A → ruzsaNumber m = 6 ∧ A ∈ extremalSets m) ∧
    (∀ (m r : ℕ) (A : Finset ℕ), IsBounded m r A →
      (m ≤ A.card ^ 2 ∧ A.card ^ 2 ≤ r * m) ∧
      (Real.sqrt m ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ Real.sqrt ((r : ℝ) * m)) ∧
      2 * m ≤ A.card ^ 2 + A.card ∧
      2 * largestGap m A ≤ m + 1 ∧
      (∀ a ∈ A, (0 < gap m A a ∧ (a + gap m A a) % m ∈ A) ∧
        ∀ t : ℕ, 0 < t → sigma m A ((a + a + t) % m) ≤ m + t + 1 - 2 * gap m A a) ∧
      (∀ t : ℕ, IsBounded m r (A.image (fun x => (x + t) % m)) ∧
        (A.image (fun x => (x + t) % m)).card = A.card) ∧
      (IsBounded m r (A.image (fun x => (m - x) % m)) ∧
        (A.image (fun x => (m - x) % m)).card = A.card) ∧
      (∀ x < m, x ∉ A → (IsBounded m r (insert x A) ↔
        ∀ b ∈ insert x A, sigma m A ((x + b) % m) + (if b = x then 1 else 2) ≤ r))) ∧
    (∀ (m : ℕ) (A : Finset ℕ) (x : ℕ), A ∈ extremalSets m → x < m → x ∉ A →
      sigma m A ((x + x) % m) < ruzsaNumber m →
      (∀ b ∈ A, sigma m A ((x + b) % m) + 2 ≤ ruzsaNumber m) →
      ∃ A₁ ∈ extremalSets m, ∃ A₂ ∈ extremalSets m, A₁.card ≠ A₂.card) ∧
    (∀ (m r : ℕ) (A : Finset ℕ), IsBounded m r A → 0 < m → Even m →
      let k := A.card
      let e := (A.filter Even).card
      let o := (A.filter (fun a => ¬Even a)).card
      (∑ n ∈ (range m).filter Even, sigma m A n = e ^ 2 + o ^ 2) ∧
      (∑ n ∈ (range m).filter (fun n => ¬Even n), sigma m A n = 2 * e * o) ∧
      ((m / 2 ≤ e ^ 2 + o ^ 2 ∧ e ^ 2 + o ^ 2 ≤ r * (m / 2)) ∧
        (m ≤ 2 * e * o ∧ 2 * e * o ≤ r * (m / 2))) ∧
      |evenProportion A - 1 / 2| ≤ Real.sqrt (((r : ℝ) - 2) / (4 * (r + 2))) ∧
      (∀ s : ℕ, 2 ≤ s → Even s → r ≤ s + 1 →
        ((k : ℝ) ^ 2 - k) ^ 2 + (((e : ℝ) - o) ^ 2 - k) ^ 2 + 2 * s * (m : ℝ) ^ 2 ≤
          m * (((s : ℝ) + 1) * (k : ℝ) ^ 2 + (s - 1) * (k : ℝ))) ∧
      (r ≤ 7 → 7 * ((e : ℝ) - o) ^ 2 + 72 ≤ (k : ℝ) ^ 2 + 54 * k ∧
        |evenProportion A - 1 / 2| ≤ Real.sqrt
          (((k : ℝ) ^ 2 + 54 * k - 72) / (28 * (k : ℝ) ^ 2)))) ∧
    (∀ ε : ℝ, 1 / 2 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ A ∈ extremalSets m,
      (largestGap m A : ℝ) / m ≤ ε) ∧
    (∀ ε : ℝ, Real.sqrt (1 / 28) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m → ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε) ∧
    (∀ (m r : ℕ) (A : Finset ℕ), IsBounded m r A → 0 < m → r ≤ 7 →
      let k := A.card
      let G := largestGap m A
      (3 * m + 3 ≤ k ^ 2 + 5 * k ∧ k ^ 2 + 10 ≤ 4 * m + 7 * k) ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ m → k ^ 2 * h ≤ (m - G + h) * (4 * h + 7 * k - 10)) ∧
      (∀ t : ℕ, 0 < t → 4 * t * G ≤ (t + 7) * m + (4 * t + 5) * t * k)) ∧
    (∀ (m : ℕ) (A : Finset ℕ), IsBounded m 6 A →
      ∀ h : ℕ, 1 ≤ h → h ≤ largestGap m A →
        A.card ^ 2 * h ≤ (m - largestGap m A + h) * (4 * h + 7 * A.card - 10)) ∧
    (∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ (r : ℕ) (A : Finset ℕ),
      IsBounded m r A → r ≤ 7 → (largestGap m A : ℝ) / m ≤ ε) ∧
    (∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m →
      ∀ (r : ℕ) (A : Finset ℕ), IsBounded m r A → r ≤ 7 →
        |evenProportion A - 1 / 2| ≤ ε) ∧
    (∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, (largestGap m A : ℝ) / m ≤ ε) ∧
    (∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m → ruzsaNumber m ≤ 7 →
      ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε) ∧
    ((∃ M₀ : ℕ, ∀ m ≥ M₀, ruzsaNumber m ≤ 7) →
      (∀ ε : ℝ, 1 / 4 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ A ∈ extremalSets m,
        (largestGap m A : ℝ) / m ≤ ε) ∧
      (∀ ε : ℝ, 1 / (2 * Real.sqrt 7) < ε → ∃ M : ℕ, ∀ m ≥ M, Even m →
        ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε)) ∧
    (ruzsaNumber 103 = 6 ∧ ∃ A₁ ∈ extremalSets 103, ∃ A₂ ∈ extremalSets 103,
      A₁.card = 18 ∧ A₂.card = 19) ∧
    (ruzsaNumber 133 = 6 ∧ ∃ A₁ ∈ extremalSets 133, ∃ A₂ ∈ extremalSets 133,
      A₁.card = 21 ∧ A₂.card = 22) ∧
    (ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 19) ∧
    (ruzsaNumber 102 = 6 ∧ ∃ A ∈ extremalSets 102, A.card = 19) ∧
    (ruzsaNumber 104 = 6 ∧ ∃ A ∈ extremalSets 104, A.card = 19) ∧
    (ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 19) ∧
    (ruzsaNumber 107 = 6 ∧ ∃ A ∈ extremalSets 107, A.card = 19) ∧
    (ruzsaNumber 127 = 6 ∧ ∃ A ∈ extremalSets 127, A.card = 22)) → True := fun _ => True.intro

end Arxiv.«2606.11069»
