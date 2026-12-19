import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin

namespace Arxiv.«2603.13178»

variable {V : Type*} [Fintype V]
def totalDegree (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (cv : V → Fin k)
    (ce : Sym2 V → Fin k) (i : Fin k) (v : V) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w ∧ ce s(v, w) = i).card + if cv v = i then 1 else 0

def IsLocallyIrregularTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (cv : V → Fin k) (ce : Sym2 V → Fin k) : Prop :=
  ∀ u v, G.Adj u v →
    totalDegree G cv ce (ce s(u, v)) u ≠ totalDegree G cv ce (ce s(u, v)) v

namespace Multipartite
open Finset
variable {r : ℕ}

def block (p : V → Fin r) (i : Fin r) : Finset V :=
  univ.filter fun x => p x = i

@[simp] lemma mem_block {p : V → Fin r} {i : Fin r} {x : V} :
    x ∈ block p i ↔ p x = i := by simp [block]

/-- Reindex the nonempty parts in order of nondecreasing size. -/
theorem sorted_blocks (p : V → Fin r) (hp : Function.Surjective p) :
    ∃ q : V → Fin r, Function.Surjective q ∧ (∀ x y, p x = p y ↔ q x = q y) ∧
      Monotone (fun i => (block q i).card) := by
  let size := fun i => (block p i).card
  let σ := Tuple.sort size
  let q := σ.symm ∘ p
  refine ⟨q, σ.symm.surjective.comp hp, ?_, ?_⟩
  · intro x y
    simp [q]
  · have hs (i : Fin r) : block q i = block p (σ i) := by
      ext x
      rw [mem_block, mem_block]
      exact σ.symm_apply_eq
    intro i j h
    change (block q i).card ≤ (block q j).card
    rw [hs i, hs j]
    exact Tuple.monotone_sort size h

def parity (i : Fin r) : Fin 2 := ⟨i.val % 2, by omega⟩

def edge (p : V → Fin r) : Sym2 V → Fin 2 :=
  Sym2.lift ⟨fun x y => parity (min (p x) (p y)), fun x y => congrArg parity (min_comm (p x) (p y))⟩

omit [Fintype V] in
@[simp] lemma edge_mk (p : V → Fin r) (x y : V) :
    edge p s(x,y) = parity (min (p x) (p y)) := rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Fin r)

def hood (c : Fin 2) (x : V) : Finset V :=
  univ.filter fun y => G.Adj x y ∧ edge p s(x,y) = c

lemma hood_iff (hg : ∀ x y, G.Adj x y ↔ p x ≠ p y) (c : Fin 2) (x z : V) :
    z ∈ hood G p c x ↔ p x ≠ p z ∧ parity (min (p x) (p z)) = c := by
  simp [hood, hg]

lemma successor_diff {i j : Fin r} (h : i < j) (hpar : parity j = parity i) :
    ∃ z : Fin r, i < z ∧ z < j ∧ parity z ≠ parity i := by
  have hm := congrArg Fin.val hpar
  change j.val % 2 = i.val % 2 at hm
  refine ⟨⟨i.val + 1, by omega⟩, by change i.val < i.val + 1; omega, by change i.val + 1 < j.val; omega, ?_⟩
  intro he
  have he' := congrArg Fin.val he
  change (i.val + 1) % 2 = i.val % 2 at he'
  omega

/-- In the earlier color, the earlier endpoint has total degree at least k+1
higher than the later endpoint. An intermediate or subsequent block
contributes the margin unless the last-block gap applies. -/
lemma ordered_gap (hg : ∀ x y, G.Adj x y ↔ p x ≠ p y)
    (k : ℕ) (hmin : ∀ i, k < (block p i).card)
    (hs : Monotone (fun i => (block p i).card))
    (hlast : ∀ i j : Fin r, i < j → j.val + 1 = r →
      (block p i).card + k ≤ (block p j).card)
    (x y : V) (h : p x < p y) :
    totalDegree G (parity ∘ p) (edge p) (parity (p x)) y + k <
      totalDegree G (parity ∘ p) (edge p) (parity (p x)) x := by
  classical
  let c := parity (p x)
  let A := hood G p c x
  let B := hood G p c y
  have sub : B \ A ⊆ block p (p x) := by
    intro z hz
    obtain ⟨hy, hx⟩ := mem_sdiff.mp hz
    rw [mem_block]
    by_contra hne
    apply hx
    rw [hood_iff G p hg] at hy ⊢
    refine ⟨Ne.symm hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hz | hz
    · rw [min_eq_right hz.le]
      rw [min_eq_right (hz.trans h).le] at hy
      exact hy.2
    · rw [min_eq_left hz.le]
  have sup : block p (p y) ⊆ A \ B := by
    intro z hz
    rw [mem_block] at hz
    apply mem_sdiff.mpr
    constructor
    · rw [hood_iff G p hg, hz, min_eq_left h.le]
      exact ⟨h.ne, rfl⟩
    · rw [hood_iff G p hg, hz]
      simp
  have hsize : (B \ A).card ≤ (block p (p y)).card := (card_le_card sub).trans (hs h.le)
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  change B.card + (if parity (p y) = c then 1 else 0) + k <
    A.card + (if c = c then 1 else 0)
  rw [ite_eq_left rfl]
  have extra (l : Fin r) (hl : p y ≠ l) (hb : block p l ⊆ A \ B) :
      (block p (p y)).card + k < (A \ B).card := by
    have hd : Disjoint (block p (p y)) (block p l) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      exact hl ((mem_block.mp hz).symm.trans (mem_block.mp hz'))
    have hle := card_le_card (union_subset sup hb)
    rw [card_union_of_disjoint hd] at hle
    exact lt_of_lt_of_le (Nat.add_lt_add_left (hmin l) _) hle
  split
  · rename_i heq
    obtain ⟨l,hxl,hly,hpar⟩ := successor_diff h heq
    have he := extra l hly.ne' (by
      intro z hz
      rw [mem_block] at hz
      rw [mem_sdiff, hood_iff G p hg, hood_iff G p hg, hz, min_eq_left hxl.le,
        min_eq_right hly.le]
      exact ⟨⟨hxl.ne,rfl⟩, fun hh => hpar hh.2⟩)
    omega
  · rename_i hne
    by_cases hy : (p y).val + 1 = r
    · have hgap := hlast (p x) (p y) h hy
      have := card_le_card sup
      have := card_le_card sub
      omega
    · let l : Fin r := ⟨(p y).val + 1, by omega⟩
      have hyl : p y < l := by change (p y).val < (p y).val + 1; omega
      have hxl := h.trans hyl
      have he := extra l hyl.ne (by
        intro z hz
        rw [mem_block] at hz
        rw [mem_sdiff, hood_iff G p hg, hood_iff G p hg, hz,
          min_eq_left hxl.le, min_eq_left hyl.le]
        exact ⟨⟨hxl.ne,rfl⟩, fun hh => hne hh.2⟩)
      omega

/-- Under bounded edge deletion the total in any fixed color decreases by at most k. -/
lemma transfer (H : SimpleGraph V) [DecidableRel H.Adj]
    (hGH : G ≤ H) (k : ℕ) (hk : ∀ x, H.degree x ≤ G.degree x + k)
    (cv : V → Fin 2) (ce : Sym2 V → Fin 2) (c : Fin 2) (x : V) :
    totalDegree G cv ce c x ≤ totalDegree H cv ce c x ∧
    totalDegree H cv ce c x ≤ totalDegree G cv ce c x + k := by
  classical
  let A := univ.filter fun z => G.Adj x z ∧ ce s(x,z) = c
  let B := univ.filter fun z => H.Adj x z ∧ ce s(x,z) = c
  have hsub : A ⊆ B := by
    intro z hz
    obtain ⟨hz',hcol⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,hGH hz',hcol⟩
  have hn : G.neighborFinset x ⊆ H.neighborFinset x := by
    intro z hz
    exact (H.mem_neighborFinset x z).mpr (hGH ((G.mem_neighborFinset x z).mp hz))
  have hdiff : B \ A ⊆ H.neighborFinset x \ G.neighborFinset x := by
    intro z hz
    obtain ⟨hz',hne⟩ := mem_sdiff.mp hz
    obtain ⟨hH,hcol⟩ := (mem_filter.mp hz').2
    refine mem_sdiff.mpr ⟨(H.mem_neighborFinset x z).mpr hH,fun h => hne ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset x z).mp h,hcol⟩
  have hcard := card_le_card hdiff
  rw [card_sdiff_of_subset hsub, card_sdiff_of_subset hn, G.card_neighborFinset_eq_degree,
    H.card_neighborFinset_eq_degree] at hcard
  have := card_le_card hsub
  have := hk x
  change A.card + _ ≤ B.card + _ ∧ B.card + _ ≤ A.card + _ + k
  omega

end Multipartite

/-- Delete at most k incident edges per vertex from a complete multipartite
graph. Two colors still suffice if every part has size greater than k and
the largest part exceeds every other part by at least k. -/
theorem tlir_le_two_sparse_deletions (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {r : ℕ} (p : V → Fin r)
    (hH : ∀ x y, H.Adj x y ↔ p x ≠ p y) (hGH : G ≤ H)
    (k : ℕ) (hk : ∀ x, H.degree x ≤ G.degree x + k)
    (hmin : ∀ i, k < (Multipartite.block p i).card)
    (hs : Monotone (fun i => (Multipartite.block p i).card))
    (hlast : ∀ i j : Fin r, i < j → j.val + 1 = r →
      (Multipartite.block p i).card + k ≤ (Multipartite.block p j).card) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  let cv := Multipartite.parity ∘ p
  let ce := Multipartite.edge p
  have aux (x y : V) (h : p x < p y) :
      totalDegree G cv ce (cv x) y < totalDegree G cv ce (cv x) x := by
    have hlo := (Multipartite.transfer G H hGH k hk cv ce (cv x) y).1
    have hhi := (Multipartite.transfer G H hGH k hk cv ce (cv x) x).2
    have hmid : totalDegree H cv ce (cv x) y + k < totalDegree H cv ce (cv x) x :=
      Multipartite.ordered_gap H p hH k hmin hs hlast x y h
    omega
  refine ⟨cv,ce,?_⟩
  intro x y hxy
  change totalDegree G cv ce (Multipartite.parity (min (p x) (p y))) x ≠
    totalDegree G cv ce (Multipartite.parity (min (p x) (p y))) y
  rcases lt_or_gt_of_ne ((hH x y).mp (hGH hxy)) with h | h
  · rw [min_eq_left h.le]
    exact (aux x y h).ne'
  · rw [min_eq_right h.le]
    exact (aux y x h).ne

/-- Two colors suffice for every number and choice of nonempty parts. -/
theorem tlir_le_two_complete_multipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (p : V → Fin r) (hp : Function.Surjective p)
    (hg : ∀ x y, G.Adj x y ↔ p x ≠ p y) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  obtain ⟨q,hq,he,hs⟩ := Multipartite.sorted_blocks p hp
  apply tlir_le_two_sparse_deletions G G q (fun x y => (hg x y).trans (not_congr (he x y)))
    le_rfl 0 (fun _ => le_rfl) _ hs
  · intro i j hij _
    exact hs hij.le
  · intro i
    obtain ⟨v,hv⟩ := hq i
    exact Finset.card_pos.mpr ⟨v,Multipartite.mem_block.mpr hv⟩

namespace Multipartite

lemma one_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (p : V → Fin r) (hg : ∀ x y, G.Adj x y ↔ p x ≠ p y)
    (cv : V → Fin 1) (ce : Sym2 V → Fin 1) (i : Fin 1) (x : V) :
    totalDegree G cv ce i x + (block p (p x)).card = Fintype.card V + 1 := by
  classical
  have h : (Finset.univ.filter fun z => G.Adj x z ∧ ce s(x,z) = i) =
      Finset.univ \ block p (p x) := by
    ext z
    simp [hg,Subsingleton.elim (ce s(x,z)) i,ne_comm]
  rw [totalDegree, h, ite_eq_left (Subsingleton.elim (cv x) i),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have := Finset.card_le_univ (block p (p x))
  omega

end Multipartite

/-- Exactly one color suffices for a complete multipartite graph if and only
if no two parts have the same size. -/
theorem tlir_one_iff_distinct_sizes (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (p : V → Fin r) (hp : Function.Surjective p)
    (hg : ∀ x y, G.Adj x y ↔ p x ≠ p y) :
    (∃ (cv : V → Fin 1) (ce : Sym2 V → Fin 1), IsLocallyIrregularTotalColoring G cv ce) ↔
      Function.Injective (fun i => (Multipartite.block p i).card) := by
  constructor
  · rintro ⟨cv,ce,hc⟩ i j he
    obtain ⟨x,rfl⟩ := hp i
    obtain ⟨y,rfl⟩ := hp j
    by_contra hne
    apply hc x y ((hg x y).mpr hne)
    have hx := Multipartite.one_degree G p hg cv ce (ce s(x,y)) x
    have hy := Multipartite.one_degree G p hg cv ce (ce s(x,y)) y
    change (Multipartite.block p (p x)).card = (Multipartite.block p (p y)).card at he
    omega
  · intro hi
    let cv : V → Fin 1 := fun _ => 0
    let ce : Sym2 V → Fin 1 := fun _ => 0
    refine ⟨cv,ce,?_⟩
    intro x y hxy he
    have hx := Multipartite.one_degree G p hg cv ce (ce s(x,y)) x
    have hy := Multipartite.one_degree G p hg cv ce (ce s(x,y)) y
    apply (hg x y).mp hxy
    apply hi
    change (Multipartite.block p (p x)).card = (Multipartite.block p (p y)).card
    omega

/-- The total local irregularity conjecture holds for every complete
multipartite graph, including the empty graph. -/
theorem tlir_two_of_isCompleteMultipartite (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsCompleteMultipartite) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  classical
  let Q := Quotient hG.setoid
  let q : V → Q := Quotient.mk _
  have hq : Function.Surjective q := fun x => Quotient.exists_rep x
  let _ : Fintype Q := Fintype.ofSurjective q hq
  let σ := Fintype.equivFin Q
  apply tlir_le_two_complete_multipartite G (σ ∘ q) (σ.surjective.comp hq)
  intro x y
  rw [Function.comp_apply, Function.comp_apply, σ.injective.ne_iff]
  change G.Adj x y ↔ ¬ (Quotient.mk hG.setoid x = Quotient.mk hG.setoid y)
  rw [Quotient.eq]
  exact not_not.symm

end Arxiv.«2603.13178»
