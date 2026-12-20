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

/-! The gate records the full round-five frontier. -/
theorem gateReference : (
    (ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 12)
    ∧
    (ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 13)
    ∧
    (ruzsaNumber 46 = 6 ∧ ∃ A ∈ extremalSets 46, A.card = 14)
    ∧
    (ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 12)
    ∧
    (ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 13)
    ∧
    (ruzsaNumber 47 = 6 ∧ ∃ A ∈ extremalSets 47, A.card = 14)
    ∧
    (ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 12)
    ∧
    (ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 13)
    ∧
    (ruzsaNumber 48 = 6 ∧ ∃ A ∈ extremalSets 48, A.card = 14)
    ∧
    (ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 12)
    ∧
    (ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 13)
    ∧
    (ruzsaNumber 49 = 6 ∧ ∃ A ∈ extremalSets 49, A.card = 14)
    ∧
    (ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 12)
    ∧
    (ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 13)
    ∧
    (ruzsaNumber 50 = 6 ∧ ∃ A ∈ extremalSets 50, A.card = 14)
    ∧
    (ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 12)
    ∧
    (ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 13)
    ∧
    (ruzsaNumber 51 = 6 ∧ ∃ A ∈ extremalSets 51, A.card = 14)
    ∧
    (ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 12)
    ∧
    (ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 13)
    ∧
    (ruzsaNumber 52 = 6 ∧ ∃ A ∈ extremalSets 52, A.card = 14)
    ∧
    (ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 13)
    ∧
    (ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 14)
    ∧
    (ruzsaNumber 53 = 6 ∧ ∃ A ∈ extremalSets 53, A.card = 15)
    ∧
    (ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 13)
    ∧
    (ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 14)
    ∧
    (ruzsaNumber 54 = 6 ∧ ∃ A ∈ extremalSets 54, A.card = 15)
    ∧
    (ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 13)
    ∧
    (ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 14)
    ∧
    (ruzsaNumber 55 = 6 ∧ ∃ A ∈ extremalSets 55, A.card = 15)
    ∧
    (ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 13)
    ∧
    (ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 14)
    ∧
    (ruzsaNumber 56 = 6 ∧ ∃ A ∈ extremalSets 56, A.card = 15)
    ∧
    (ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 13)
    ∧
    (ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 14)
    ∧
    (ruzsaNumber 57 = 6 ∧ ∃ A ∈ extremalSets 57, A.card = 15)
    ∧
    (ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 13)
    ∧
    (ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 14)
    ∧
    (ruzsaNumber 58 = 6 ∧ ∃ A ∈ extremalSets 58, A.card = 15)
    ∧
    (ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 13)
    ∧
    (ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 14)
    ∧
    (ruzsaNumber 59 = 6 ∧ ∃ A ∈ extremalSets 59, A.card = 15)
    ∧
    (ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 13)
    ∧
    (ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 14)
    ∧
    (ruzsaNumber 60 = 6 ∧ ∃ A ∈ extremalSets 60, A.card = 15)
    ∧
    (ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 14)
    ∧
    (ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 15)
    ∧
    (ruzsaNumber 61 = 6 ∧ ∃ A ∈ extremalSets 61, A.card = 16)
    ∧
    (ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 14)
    ∧
    (ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 15)
    ∧
    (ruzsaNumber 62 = 6 ∧ ∃ A ∈ extremalSets 62, A.card = 16)
    ∧
    (ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 14)
    ∧
    (ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 15)
    ∧
    (ruzsaNumber 63 = 6 ∧ ∃ A ∈ extremalSets 63, A.card = 16)
    ∧
    (ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 14)
    ∧
    (ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 15)
    ∧
    (ruzsaNumber 64 = 6 ∧ ∃ A ∈ extremalSets 64, A.card = 16)
    ∧
    (ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 14)
    ∧
    (ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 15)
    ∧
    (ruzsaNumber 65 = 6 ∧ ∃ A ∈ extremalSets 65, A.card = 16)
    ∧
    (ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 14)
    ∧
    (ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 15)
    ∧
    (ruzsaNumber 66 = 6 ∧ ∃ A ∈ extremalSets 66, A.card = 16)
    ∧
    (ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 14)
    ∧
    (ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 15)
    ∧
    (ruzsaNumber 67 = 6 ∧ ∃ A ∈ extremalSets 67, A.card = 16)
    ∧
    (ruzsaNumber 68 = 6 ∧ ∃ A ∈ extremalSets 68, A.card = 15)
    ∧
    (ruzsaNumber 68 = 6 ∧ ∃ A ∈ extremalSets 68, A.card = 16)
    ∧
    (ruzsaNumber 69 = 6 ∧ ∃ A ∈ extremalSets 69, A.card = 15)
    ∧
    (ruzsaNumber 69 = 6 ∧ ∃ A ∈ extremalSets 69, A.card = 16)
    ∧
    (ruzsaNumber 70 = 6 ∧ ∃ A ∈ extremalSets 70, A.card = 15)
    ∧
    (ruzsaNumber 70 = 6 ∧ ∃ A ∈ extremalSets 70, A.card = 16)
    ∧
    (ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 15)
    ∧
    (ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 16)
    ∧
    (ruzsaNumber 71 = 6 ∧ ∃ A ∈ extremalSets 71, A.card = 17)
    ∧
    (ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 15)
    ∧
    (ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 16)
    ∧
    (ruzsaNumber 72 = 6 ∧ ∃ A ∈ extremalSets 72, A.card = 17)
    ∧
    (ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 15)
    ∧
    (ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 16)
    ∧
    (ruzsaNumber 73 = 6 ∧ ∃ A ∈ extremalSets 73, A.card = 17)
    ∧
    (ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 15)
    ∧
    (ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 16)
    ∧
    (ruzsaNumber 74 = 6 ∧ ∃ A ∈ extremalSets 74, A.card = 17)
    ∧
    (ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 15)
    ∧
    (ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 16)
    ∧
    (ruzsaNumber 75 = 6 ∧ ∃ A ∈ extremalSets 75, A.card = 17)
    ∧
    (ruzsaNumber 76 = 6 ∧ ∃ A ∈ extremalSets 76, A.card = 16)
    ∧
    (ruzsaNumber 76 = 6 ∧ ∃ A ∈ extremalSets 76, A.card = 17)
    ∧
    (ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 15)
    ∧
    (ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 16)
    ∧
    (ruzsaNumber 77 = 6 ∧ ∃ A ∈ extremalSets 77, A.card = 17)
    ∧
    (ruzsaNumber 78 = 6 ∧ ∃ A ∈ extremalSets 78, A.card = 16)
    ∧
    (ruzsaNumber 78 = 6 ∧ ∃ A ∈ extremalSets 78, A.card = 17)
    ∧
    (ruzsaNumber 79 = 6 ∧ ∃ A ∈ extremalSets 79, A.card = 16)
    ∧
    (ruzsaNumber 79 = 6 ∧ ∃ A ∈ extremalSets 79, A.card = 17)
    ∧
    (ruzsaNumber 80 = 6 ∧ ∃ A ∈ extremalSets 80, A.card = 16)
    ∧
    (ruzsaNumber 80 = 6 ∧ ∃ A ∈ extremalSets 80, A.card = 17)
    ∧
    (ruzsaNumber 81 = 6 ∧ ∃ A ∈ extremalSets 81, A.card = 16)
    ∧
    (ruzsaNumber 81 = 6 ∧ ∃ A ∈ extremalSets 81, A.card = 17)
    ∧
    (ruzsaNumber 82 = 6 ∧ ∃ A ∈ extremalSets 82, A.card = 16)
    ∧
    (ruzsaNumber 82 = 6 ∧ ∃ A ∈ extremalSets 82, A.card = 17)
    ∧
    (ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 16)
    ∧
    (ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 17)
    ∧
    (ruzsaNumber 83 = 6 ∧ ∃ A ∈ extremalSets 83, A.card = 18)
    ∧
    (ruzsaNumber 84 = 6 ∧ ∃ A ∈ extremalSets 84, A.card = 16)
    ∧
    (ruzsaNumber 84 = 6 ∧ ∃ A ∈ extremalSets 84, A.card = 18)
    ∧
    (ruzsaNumber 85 = 6 ∧ ∃ A ∈ extremalSets 85, A.card = 17)
    ∧
    (ruzsaNumber 85 = 6 ∧ ∃ A ∈ extremalSets 85, A.card = 18)
    ∧
    (ruzsaNumber 86 = 6 ∧ ∃ A ∈ extremalSets 86, A.card = 18)
    ∧
    (ruzsaNumber 87 = 6 ∧ ∃ A ∈ extremalSets 87, A.card = 17)
    ∧
    (ruzsaNumber 87 = 6 ∧ ∃ A ∈ extremalSets 87, A.card = 18)
    ∧
    (ruzsaNumber 88 = 6 ∧ ∃ A ∈ extremalSets 88, A.card = 18)
    ∧
    (ruzsaNumber 89 = 6 ∧ ∃ A ∈ extremalSets 89, A.card = 17)
    ∧
    (ruzsaNumber 89 = 6 ∧ ∃ A ∈ extremalSets 89, A.card = 18)
    ∧
    (ruzsaNumber 90 = 6 ∧ ∃ A ∈ extremalSets 90, A.card = 18)
    ∧
    (ruzsaNumber 91 = 6 ∧ ∃ A ∈ extremalSets 91, A.card = 17)
    ∧
    (ruzsaNumber 91 = 6 ∧ ∃ A ∈ extremalSets 91, A.card = 18)
    ∧
    (ruzsaNumber 92 = 6 ∧ ∃ A ∈ extremalSets 92, A.card = 18)
    ∧
    (ruzsaNumber 93 = 6 ∧ ∃ A ∈ extremalSets 93, A.card = 18)
    ∧
    (ruzsaNumber 93 = 6 ∧ ∃ A ∈ extremalSets 93, A.card = 19)
    ∧
    (ruzsaNumber 94 = 6 ∧ ∃ A ∈ extremalSets 94, A.card = 18)
    ∧
    (ruzsaNumber 95 = 6 ∧ ∃ A ∈ extremalSets 95, A.card = 19)
    ∧
    (ruzsaNumber 96 = 6 ∧ ∃ A ∈ extremalSets 96, A.card = 18)
    ∧
    (ruzsaNumber 97 = 6 ∧ ∃ A ∈ extremalSets 97, A.card = 19)
    ∧
    (ruzsaNumber 98 = 6 ∧ ∃ A ∈ extremalSets 98, A.card = 19)
    ∧
    (ruzsaNumber 99 = 6 ∧ ∃ A ∈ extremalSets 99, A.card = 19)
    ∧
    (ruzsaNumber 100 = 6 ∧ ∃ A ∈ extremalSets 100, A.card = 19)
    ∧
    (ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 18)
    ∧
    (ruzsaNumber 101 = 6 ∧ ∃ A ∈ extremalSets 101, A.card = 19)
    ∧
    (ruzsaNumber 102 = 6 ∧ ∃ A ∈ extremalSets 102, A.card = 19)
    ∧
    (ruzsaNumber 103 = 6 ∧ ∃ A ∈ extremalSets 103, A.card = 18)
    ∧
    (ruzsaNumber 103 = 6 ∧ ∃ A ∈ extremalSets 103, A.card = 19)
    ∧
    (ruzsaNumber 104 = 6 ∧ ∃ A ∈ extremalSets 104, A.card = 19)
    ∧
    (ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 19)
    ∧
    (ruzsaNumber 105 = 6 ∧ ∃ A ∈ extremalSets 105, A.card = 20)
    ∧
    (ruzsaNumber 106 = 6 ∧ ∃ A ∈ extremalSets 106, A.card = 19)
    ∧
    (ruzsaNumber 107 = 6 ∧ ∃ A ∈ extremalSets 107, A.card = 19)
    ∧
    (ruzsaNumber 108 = 6 ∧ ∃ A ∈ extremalSets 108, A.card = 19)
    ∧
    (ruzsaNumber 109 = 6 ∧ ∃ A ∈ extremalSets 109, A.card = 20)
    ∧
    (ruzsaNumber 110 = 6 ∧ ∃ A ∈ extremalSets 110, A.card = 20)
    ∧
    (ruzsaNumber 111 = 6 ∧ ∃ A ∈ extremalSets 111, A.card = 19)
    ∧
    (ruzsaNumber 112 = 6 ∧ ∃ A ∈ extremalSets 112, A.card = 20)
    ∧
    (ruzsaNumber 114 = 6 ∧ ∃ A ∈ extremalSets 114, A.card = 20)
    ∧
    (ruzsaNumber 115 = 6 ∧ ∃ A ∈ extremalSets 115, A.card = 20)
    ∧
    (ruzsaNumber 117 = 6 ∧ ∃ A ∈ extremalSets 117, A.card = 21)
    ∧
    (ruzsaNumber 127 = 6 ∧ ∃ A ∈ extremalSets 127, A.card = 22)
    ∧
    (ruzsaNumber 133 = 6 ∧ ∃ A ∈ extremalSets 133, A.card = 21)
    ∧
    (ruzsaNumber 133 = 6 ∧ ∃ A ∈ extremalSets 133, A.card = 22)) → True := fun _ => True.intro

end Arxiv.«2606.11069»
