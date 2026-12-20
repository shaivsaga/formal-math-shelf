import Mathlib

namespace Game7

open scoped Classical

noncomputable def innerEdgesOn {V : Type} [Fintype V] (G : SimpleGraph V) (A : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

noncomputable def innerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

def blowUp {n m : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n × Fin m) :=
  { Adj := fun x y => H.Adj x.1 y.1
    symm := by
      exact ⟨fun (x y : Fin n × Fin m) h => H.symm.symm x.1 y.1 h⟩
    loopless := by
      exact ⟨fun (x : Fin n × Fin m) h => H.loopless.irrefl x.1 h⟩ }

@[simp] theorem blowUp_adj {n m : ℕ} (H : SimpleGraph (Fin n)) (x y : Fin n × Fin m) :
    (blowUp H).Adj x y ↔ H.Adj x.1 y.1 := Iff.rfl

theorem blowUp_cliqueFree {n m : ℕ} {H : SimpleGraph (Fin n)}
    (hfree : H.CliqueFree 4) : (blowUp (m := m) H).CliqueFree 4 := by
  intro s hs
  rcases (SimpleGraph.isNClique_iff (G := blowUp (m := m) H)).mp hs with ⟨hc, hcard⟩
  have hinj : Set.InjOn Prod.fst (s : Set (Fin n × Fin m)) := by
    intro a ha b hb hab
    by_contra hne
    have hadj : (blowUp H).Adj a b :=
      ((SimpleGraph.isClique_iff (G := blowUp (m := m) H)).mp hc) ha hb hne
    have hloop := hadj
    simp [hab] at hloop
  have himg : (s.image Prod.fst).card = s.card :=
    Finset.card_image_iff.mpr hinj
  have himgcard : (s.image Prod.fst).card = 4 := by
    rw [himg, hcard]
  have hclique : H.IsClique ((s.image Prod.fst : Finset (Fin n)) : Set (Fin n)) := by
    apply (SimpleGraph.isClique_iff (G := H)).mpr
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := by
      intro hab
      apply hxy
      exact congrArg Prod.fst hab
    exact ((SimpleGraph.isClique_iff (G := blowUp (m := m) H)).mp hc) ha hb hab
  apply hfree (s.image Prod.fst)
  exact (SimpleGraph.isNClique_iff (G := H)).mpr ⟨hclique, himgcard⟩

@[simp] theorem innerEdges_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    innerEdges G ∅ = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro e he hAll
  have hnon : ∀ e : Sym2 (Fin n), ¬ (∀ v ∈ e, v ∈ (∅ : Finset (Fin n))) := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y hall
    have hx : x ∈ (∅ : Finset (Fin n)) := hall x (by simp)
    simp at hx
  exact hnon e hAll

end Game7

namespace Game7

open scoped Classical

def cutGraph {n : ℕ} (A : Finset (Fin n)) : SimpleGraph (Fin n) :=
  { Adj := fun x y => (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)
    symm := by
      exact ⟨by aesop⟩
    loopless := by
      exact ⟨by
        intro x hx
        rcases hx with h | h <;> exact h.2 h.1⟩ }

lemma innerEdges_eq_zero_of_no_internal {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n))
    (hno : ∀ e ∈ G.edgeFinset, ¬ (∀ v ∈ e, v ∈ A)) :
    innerEdges G A = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro e he
  exact hno e he

theorem cutGraph_innerEdges_zero {n : ℕ} (A : Finset (Fin n)) :
    innerEdges (cutGraph A) A = 0 ∧ innerEdges (cutGraph A) Aᶜ = 0 := by
  constructor
  · apply innerEdges_eq_zero_of_no_internal
    intro e he hall
    refine Sym2.inductionOn e ?_ he hall
    intro x y hxy hxyA
    have hadj : (cutGraph A).Adj x y :=
      (SimpleGraph.mem_edgeSet (G := cutGraph A)).mp
        ((SimpleGraph.mem_edgeFinset (G := cutGraph A)).mp hxy)
    rcases hadj with h | h
    · exact h.2 (hxyA y (by simp))
    · exact h.2 (hxyA x (by simp))
  · apply innerEdges_eq_zero_of_no_internal
    intro e he hall
    refine Sym2.inductionOn e ?_ he hall
    intro x y hxy hxyAc
    have hadj : (cutGraph A).Adj x y :=
      (SimpleGraph.mem_edgeSet (G := cutGraph A)).mp
        ((SimpleGraph.mem_edgeFinset (G := cutGraph A)).mp hxy)
    rcases hadj with h | h
    · have hxnot : x ∉ A := by simpa using hxyAc x (by simp)
      exact hxnot h.1
    · have hynot : y ∉ A := by simpa using hxyAc y (by simp)
      exact hynot h.1

end Game7

namespace Game7

open scoped Classical

lemma indicator_product {V : Type} [DecidableEq V] (T : Finset V) (e : Sym2 V) :
    (∏ x ∈ e.toFinset, if x ∈ T then 1 else 0) =
      if ∀ v ∈ e, v ∈ T then 1 else 0 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    by_cases hxy : x = y
    · subst y
      simp [Sym2.toFinset_mk_eq]
    · rw [Sym2.toFinset_mk_eq, Finset.prod_pair hxy]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]

/-- The zero-one edge quadratic form associated to a vertex set. -/
noncomputable def edgeQuadraticOn {V : Type} [Fintype V] (H : SimpleGraph V)
    (T : Finset V) : ℕ :=
  ∑ e ∈ H.edgeFinset, if ∀ v ∈ e, v ∈ T then 1 else 0

noncomputable def edgeQuadratic {n : ℕ} (H : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : ℕ := edgeQuadraticOn H T

theorem innerEdges_eq_edgeQuadratic {n : ℕ} (H : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : innerEdges H T = edgeQuadratic H T := by
  unfold innerEdges edgeQuadratic edgeQuadraticOn
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : ∀ v ∈ e, v ∈ T <;> simp [h]

/-- The same quadratic identity specializes to every blow-up graph. -/
theorem blowUp_innerEdges_quadratic {n m : ℕ} (H : SimpleGraph (Fin n))
    (A : Finset (Fin n × Fin m)) :
    innerEdgesOn (blowUp (m := m) H) A =
      edgeQuadraticOn (blowUp (m := m) H) A := by
  unfold innerEdgesOn edgeQuadraticOn
  rw [Finset.card_filter]

end Game7

namespace Game7

theorem cutGraph_innerEdges_zero_fixed :
    ∀ A : Finset (Fin 8),
      innerEdges (cutGraph A) A = 0 ∧ innerEdges (cutGraph A) Aᶜ = 0 := by
  intro A
  exact cutGraph_innerEdges_zero A

theorem innerEdges_eq_edgeQuadratic_fixed :
    ∀ H : SimpleGraph (Fin 8), ∀ T : Finset (Fin 8),
      innerEdges H T = edgeQuadratic H T := by
  intro H T
  exact innerEdges_eq_edgeQuadratic H T

theorem blowUp_innerEdges_quadratic_fixed :
    ∀ H : SimpleGraph (Fin 3), ∀ A : Finset (Fin 3 × Fin 2),
      innerEdgesOn (blowUp (m := 2) H) A = edgeQuadraticOn (blowUp (m := 2) H) A := by
  intro H A
  exact blowUp_innerEdges_quadratic H A

end Game7

namespace Game7

def cutGraphFixedStatement : Prop :=
  ∀ A : Finset (Fin 8),
    innerEdges (cutGraph A) A = 0 ∧ innerEdges (cutGraph A) Aᶜ = 0

theorem cutGraph_innerEdges_zero_fixed' : cutGraphFixedStatement := by
  intro A
  exact cutGraph_innerEdges_zero A

def innerQuadraticFixedStatement : Prop :=
  ∀ H : SimpleGraph (Fin 8), ∀ T : Finset (Fin 8),
    innerEdges H T = edgeQuadratic H T

theorem innerEdges_eq_edgeQuadratic_fixed' : innerQuadraticFixedStatement := by
  intro H T
  exact innerEdges_eq_edgeQuadratic H T

def blowUpQuadraticFixedStatement : Prop :=
  ∀ H : SimpleGraph (Fin 3), ∀ A : Finset (Fin 3 × Fin 2),
    innerEdgesOn (blowUp (m := 2) H) A = edgeQuadraticOn (blowUp (m := 2) H) A

theorem blowUp_innerEdges_quadratic_fixed' : blowUpQuadraticFixedStatement := by
  intro H A
  exact blowUp_innerEdges_quadratic H A

end Game7

namespace Game7

theorem cutGraph_innerEdges_zero_graded : cutGraphFixedStatement := by exact cutGraph_innerEdges_zero_fixed'
theorem innerEdges_eq_edgeQuadratic_graded : innerQuadraticFixedStatement := by exact innerEdges_eq_edgeQuadratic_fixed'
theorem blowUp_innerEdges_quadratic_graded : blowUpQuadraticFixedStatement := by exact blowUp_innerEdges_quadratic_fixed'

end Game7
