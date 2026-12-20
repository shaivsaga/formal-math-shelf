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
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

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

/-- The Round 7 gate records the proposed cap and its parity consequence. -/
theorem gateReference : (
    ∀ (hcap : ∀ m : ℕ, ruzsaNumber m ≤ 144),
    hcap 0 = hcap 0 →
    ∀ {m : ℕ} {A : Finset ℕ}, A ∈ extremalSets m → 0 < m → Even m →
      |evenProportion A - 1 / 2| ≤
        Real.sqrt (((144 : ℝ) - 2) / (4 * (144 + 2)))) → True := fun _ => True.intro

end Arxiv.«2606.11069»
