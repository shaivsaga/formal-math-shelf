import Mathlib

open scoped Classical

namespace Arxiv.«2611.07082»

noncomputable def innerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

/--
A uniform finite obstruction to the balanced-bipartition estimate refutes the
asymptotic conjecture.  The obstruction is stated on `Fin (k*m)`, so it is
immediately applicable to any explicit (possibly weighted) blow-up after an
indexing equivalence.
-/
theorem no_k4_balanced_bipartition_of_uniform_obstruction
    (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : (425 / 6498 : ℝ) < c)
    (F : ∀ m : ℕ, SimpleGraph (Fin (k * m)))
    (hfree : ∀ m : ℕ, (F m).CliqueFree 4)
    (hlb : ∀ m : ℕ, ∀ A : Finset (Fin (k * m)),
      |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 →
      c * ((k * m : ℕ) : ℝ) ^ 2 ≤
        max (innerEdges (F m) A : ℝ) (innerEdges (F m) Aᶜ : ℝ)) :
    ¬ (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      G.CliqueFree 4 →
        ∃ A : Finset (Fin n),
          |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
            (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
            (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2) := by
  intro hconj
  let ε : ℝ := (c - (425 / 6498 : ℝ)) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  obtain ⟨N, hN⟩ := hconj ε hε
  let m : ℕ := N + 1
  have hNm : N ≤ k * m := by
    dsimp [m]
    calc
      N ≤ N + 1 := Nat.le_add_right N 1
      _ ≤ k * (N + 1) := Nat.le_mul_of_pos_left (N + 1) hk
  obtain ⟨A, hbal, hA, hAc⟩ := hN (k * m) hNm (F m) (hfree m)
  have hlow := hlb m A hbal
  have hupper :
      max (innerEdges (F m) A : ℝ) (innerEdges (F m) Aᶜ : ℝ) ≤
        (425 / 6498 + ε) * ((k * m : ℕ) : ℝ) ^ 2 := by
    exact max_le hA hAc
  have hkm_pos : 0 < k * m := by
    dsimp [m]
    exact Nat.mul_pos hk (Nat.succ_pos N)
  have hsquare_pos : 0 < ((k * m : ℕ) : ℝ) ^ 2 := by positivity
  have hstrict : (425 / 6498 + ε : ℝ) < c := by
    dsimp [ε]
    linarith
  nlinarith

end Arxiv.«2611.07082»
