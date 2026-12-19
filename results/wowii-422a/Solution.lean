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
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Written on the Wall II, Conjecture 422a

The two graphs have eight binary words of length three and three disjoint
cliques, one for each coordinate. A clique vertex carries a bit and is
adjacent to the words that disagree with its bit at that coordinate.

With four copies of each label the graph has order 32 and the words form
an independent maximum-degree layer. For order 31, delete one copy of the
last coordinate's true label and add the two diagonals of the square of
words ending in false. Each affected word loses one edge and gains one.
The correction term still vanishes because there are only two diagonals.

The Formal Conjectures statement credits Akmal Bakhodirov's 63-vertex
counterexample (PALOMAR-2026-12-03-000106).
-/

namespace WrittenOnTheWallII.GraphConjecture422a

open SimpleGraph

abbrev Word := Fin 3 → Bool
abbrev Slot := Fin 3 × Bool × Fin 4

/-- Setting `short` to true removes exactly one copy. -/
abbrev Label (short : Bool) := {c : Slot // short = false ∨ c ≠ (2, true, 3)}
abbrev Vertex (short : Bool) := Word ⊕ Label short

def label (short : Bool) (i : Fin 3) (a : Bool) : Label short :=
  ⟨(i, a, 0), Or.inr (by simp)⟩

def diagonal (short : Bool) (p q : Word) : Prop :=
  short = true ∧ p 2 = false ∧ q 2 = false ∧ p 0 ≠ q 0 ∧ p 1 ≠ q 1

instance (short : Bool) : DecidableRel (diagonal short) := by
  intro p q
  unfold diagonal
  infer_instance

variable (short : Bool)

def adjacent : Vertex short → Vertex short → Prop
  | .inl p, .inl q => diagonal short p q
  | .inl p, .inr c => p c.val.1 ≠ c.val.2.1
  | .inr c, .inl p => p c.val.1 ≠ c.val.2.1
  | .inr c, .inr d => c.val.1 = d.val.1 ∧ c ≠ d

def graph : SimpleGraph (Vertex short) where
  Adj := adjacent short
  symm := by
    constructor
    rintro (p | c) (q | d) h
    · obtain ⟨hb, hp, hq, h₀, h₁⟩ := h
      exact ⟨hb, hq, hp, h₀.symm, h₁.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (p | c) <;> simp [adjacent, diagonal]

instance : DecidableRel (graph short).Adj := by
  intro v w
  change Decidable (adjacent short v w)
  cases v <;> cases w <;> simp only [adjacent] <;> infer_instance

def origin : Word := fun _ => false

theorem card_vertex : ∀ b : Bool, Fintype.card (Vertex b) = if b then 31 else 32 := by
  decide +kernel

theorem graph_connected : (graph short).Connected := by
  rw [connected_iff_exists_forall_reachable]
  have h : ∀ c : Label short, (graph short).Reachable (.inl origin) (.inr c) := by
    intro c
    let d := label short c.val.1 true
    have hd : (graph short).Adj (.inl origin) (.inr d) := by
      change false ≠ true
      decide
    by_cases e : d = c
    · exact e ▸ hd.reachable
    · have he : (graph short).Adj (.inr d) (.inr c) := ⟨rfl, e⟩
      exact hd.reachable.trans he.reachable
  refine ⟨.inl origin, ?_⟩
  rintro (p | c)
  · let d := label short 0 (!(p 0))
    have hd : (graph short).Adj (.inr d) (.inl p) := (Bool.not_ne_self _).symm
    exact (h d).trans hd.reachable
  · exact h c

theorem degree_word : ∀ (b : Bool) (p : Word), (graph b).degree (.inl p) = 12 := by
  decide +kernel

theorem degree_label : ∀ (b : Bool) (c : Label b),
    (graph b).degree (.inr c) = if b = true ∧ c.val.1 = 2 then 10 else 11 := by
  decide +kernel

theorem max_degree : (graph short).maxDegree = 12 := by
  apply le_antisymm
  · apply (graph short).maxDegree_le_of_forall_degree_le
    rintro (p | c)
    · exact (degree_word short p).le
    · rw [degree_label]
      split <;> decide
  · rw [← degree_word short origin]
    exact (graph short).degree_le_maxDegree _

def layer : Finset (Vertex short) :=
  Finset.univ.filter fun v => (graph short).degree v = (graph short).maxDegree

@[simp] theorem word_mem_layer (p : Word) : .inl p ∈ layer short := by
  simp [layer, max_degree, degree_word]

@[simp] theorem label_notMem_layer (c : Label short) : .inr c ∉ layer short := by
  simp [layer, max_degree, degree_label]
  split <;> decide

theorem layer_card : (layer short).card = 8 := by
  have heq : layer short = Finset.univ.image (Sum.inl : Word → Vertex short) := by
    ext v
    cases v <;> simp
  rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]
  simp [Word]

def corner (x y : Bool) : Word :=
  fun i => if i = 0 then x else if i = 1 then y else false

def diagonals : Finset (Sym2 (Vertex short)) :=
  if short then
    {s(.inl (corner false false), .inl (corner true true)),
     s(.inl (corner false true), .inl (corner true false))}
  else ∅

theorem layer_edges : internalEdges (graph short) (layer short) = diagonals short := by
  have hpair : ∀ (b : Bool) (p q : Word),
      diagonal b p q ↔ s(.inl p, .inl q) ∈ diagonals b := by
    intro b
    cases b <;> simp [diagonals, diagonal]
    decide +kernel
  ext e
  refine Sym2.inductionOn e ?_
  intro v w
  simp only [internalEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
  cases v <;> cases w
  · rw [← hpair]
    simp [graph, adjacent, Sym2.toFinset_mk_eq, Finset.insert_subset_iff]
  all_goals
    simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, diagonals]
    split <;> simp

theorem layer_edge_count :
    (internalEdges (graph short) (layer short)).card = if short then 2 else 0 := by
  rw [layer_edges]
  cases short <;> decide +kernel

abbrev Outside := ↥(↑(layer short)ᶜ : Set (Vertex short))

def coordinate : Vertex short → Fin 3
  | .inl _ => 0
  | .inr c => c.val.1

def representative (i : Fin 3) : Outside short :=
  ⟨.inr (label short i false), by simp⟩

/-- After the maximum layer is deleted, an independent set can use each
coordinate at most once. One vertex per coordinate realizes equality. -/
theorem outside_indepNum :
    ((graph short).induce (↑(layer short)ᶜ : Set (Vertex short))).indepNum = 3 := by
  let H := (graph short).induce (↑(layer short)ᶜ : Set (Vertex short))
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := H)
    have hinj : Set.InjOn (fun v : Outside short => coordinate short v.val) (↑s : Set _) := by
      rintro ⟨p | c, hv⟩ hx ⟨q | d, hw⟩ hy heq
      all_goals simp at hv hw
      by_contra hne
      exact hs.isIndepSet hx hy hne ⟨heq, fun h => hne (Subtype.ext (congrArg Sum.inr h))⟩
    rw [← hs.card_eq, ← Finset.card_image_of_injOn hinj]
    simpa using (s.image fun v => coordinate short v.val).card_le_univ
  · have hinj : Function.Injective (representative short) := by
      intro i j h
      exact congrArg (fun v : Outside short => coordinate short v.val) h
    have hind : H.IsIndepSet (↑(Finset.univ.image (representative short)) : Set _) := by
      intro v hv w hw hne hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      change i = j ∧ _ at hadj
      exact hne (congrArg (representative short) hadj.1)
    simpa [Finset.card_image_of_injective _ hinj] using hind.card_le_indepNum

/-- The all-zero word and one zero-labelled vertex per clique. -/
def witness : Finset (Vertex short) :=
  insert (.inl origin) (Finset.univ.image fun i => .inr (label short i false))

theorem witness_spec : (graph short).IsNIndepDominatingSet 4 (witness short) := by
  refine ⟨?_, ?_, ?_⟩
  · cases short <;> decide +kernel
  · have hmem (i : Fin 3) : .inr (label short i false) ∈ witness short :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rintro (p | c)
    · by_cases hp : p = origin
      · exact Or.inl (hp ▸ Finset.mem_insert_self _ _)
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
        exact Or.inr ⟨_, hmem i, hi⟩
    · by_cases hc : c = label short c.val.1 false
      · left
        exact hc.symm ▸ hmem c.val.1
      · exact Or.inr ⟨_, hmem c.val.1, rfl, hc⟩
  · cases short <;> decide +kernel

/-- Choose a word agreeing with all selected labels. No selected label
dominates that word, so the set contains a word. -/
theorem exists_word {s : Finset (Vertex short)} (hs : (graph short).IsIndepSet s)
    (hd : (graph short).IsDominating s) : ∃ p : Word, .inl p ∈ s := by
  have bit (i : Fin 3) : ∃ a : Bool,
      ∀ c : Label short, .inr c ∈ s → c.val.1 = i → a = c.val.2.1 := by
    by_cases h : ∃ c : Label short, .inr c ∈ s ∧ c.val.1 = i
    · obtain ⟨c, hc, hi⟩ := h
      refine ⟨c.val.2.1, ?_⟩
      intro d hd hj
      have heq : c = d := by
        by_contra hne
        exact hs hc hd (fun e => hne (Sum.inr.inj e)) ⟨hi.trans hj.symm, hne⟩
      rw [heq]
    · exact ⟨false, fun c hc hi => (h ⟨c, hc, hi⟩).elim⟩
  obtain ⟨p, hp⟩ := Classical.skolem.mp bit
  rcases hd (.inl p) with h | ⟨q | c, hv, ha⟩
  · exact ⟨p, h⟩
  · exact ⟨q, hv⟩
  · exact (ha (hp c.val.1 c hv rfl)).elim

def coveredBy (t v : Vertex short) : Prop := t = v ∨ (graph short).Adj t v

/-- Three targets missed by the selected word and requiring different
dominators force three additional vertices. -/
theorem count_targets {s : Finset (Vertex short)} (hd : (graph short).IsDominating s)
    (p : Word) (hp : .inl p ∈ s) (T : Fin 3 → Vertex short)
    (miss : ∀ i, ¬coveredBy short (T i) (.inl p))
    (sep : ∀ v ∈ s, ∀ i j, coveredBy short (T i) v → coveredBy short (T j) v → i = j) :
    4 ≤ s.card := by
  have cover (i : Fin 3) : ∃ v : ↥(s.erase (.inl p)), coveredBy short (T i) v.val := by
    have h : ∃ v ∈ s, coveredBy short (T i) v := by
      rcases hd (T i) with h | ⟨v, hv, ha⟩
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, hv, Or.inr ha⟩
    obtain ⟨v, hv, hc⟩ := h
    have hne : v ≠ .inl p := fun e => miss i (e ▸ hc)
    exact ⟨⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩⟩, hc⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp cover
  have hinj : Function.Injective f := by
    intro i j e
    exact sep _ (Finset.mem_of_mem_erase (f j).property) i j (e ▸ hf i) (hf j)
  have h : 3 ≤ (s.erase (.inl p)).card := by
    simpa using Fintype.card_le_of_injective f hinj
  rw [Finset.card_erase_of_mem hp] at h
  omega

def flipBit (p : Word) (i : Fin 3) : Word :=
  fun j => if i = j then !(p j) else p j

theorem flipBit_diff (p : Word) (i j : Fin 3) : flipBit p i j ≠ p j ↔ i = j := by
  by_cases h : i = j <;> simp [flipBit, h]

/-- When a selected word lies off the diagonals, its three one-bit changes
are separate targets. Only the change at the last bit can reach the square
carrying the diagonals. -/
theorem count_off_square {s : Finset (Vertex short)} (hs : (graph short).IsIndepSet s)
    (hd : (graph short).IsDominating s) (p : Word) (hp : .inl p ∈ s)
    (off : ¬(short = true ∧ p 2 = false)) : 4 ≤ s.card := by
  refine count_targets short hd p hp (fun i => .inl (flipBit p i)) ?_ ?_
  · intro i h
    rcases h with e | ha
    · exact (flipBit_diff p i i).mpr rfl (congrFun (Sum.inl.inj e) i)
    · exact off ⟨ha.1, ha.2.2.1⟩
  · rintro (q | c) hv i j hi hj
    · simp only [coveredBy, graph, adjacent, Sum.inl.injEq] at hi hj
      by_cases hq : short = true ∧ q 2 = false
      · have unique (k : Fin 3) (h : flipBit p k = q ∨ diagonal short (flipBit p k) q) :
            k = 2 := by
          have hk : flipBit p k 2 = false := h.elim (fun e => e.symm ▸ hq.2) (fun ha => ha.2.1)
          exact (flipBit_diff p k 2).mp (fun e => off ⟨hq.1, e.symm.trans hk⟩)
        exact (unique i hi).trans (unique j hj).symm
      · have he : flipBit p i = flipBit p j :=
          (hi.resolve_right fun ha => hq ⟨ha.1, ha.2.2.1⟩).trans
            (hj.resolve_right fun ha => hq ⟨ha.1, ha.2.2.1⟩).symm
        apply (flipBit_diff p i j).mp
        rw [he]
        exact (flipBit_diff p j j).mpr rfl
    · have he : p c.val.1 = c.val.2.1 := by
        by_contra h
        exact hs hp hv (by simp) h
      simp [coveredBy, graph, adjacent, ← he, flipBit_diff] at hi hj
      exact hi.trans hj.symm

/-- If every selected word is on the square, each differs from a fixed
selected word in at most one bit. Opposite corners are adjacent. Take as
targets the three clique vertices agreeing with the fixed word. -/
theorem count_on_square {s : Finset (Vertex short)} (hs : (graph short).IsIndepSet s)
    (hd : (graph short).IsDominating s) (p : Word) (hp : .inl p ∈ s)
    (onFace : ∀ q : Word, .inl q ∈ s → short = true ∧ q 2 = false) : 4 ≤ s.card := by
  refine count_targets short hd p hp (fun i => .inr (label short i (p i))) ?_ ?_
  · intro i
    simp [coveredBy, graph, adjacent, label]
  · rintro (q | c) hv i j hi hj
    · simp [coveredBy, graph, adjacent, label] at hi hj
      obtain ⟨hb, hp₂⟩ := onFace p hp
      have hq₂ := (onFace q hv).2
      have hi₂ : i ≠ 2 := fun h => hi (h ▸ hq₂.trans hp₂.symm)
      have hj₂ : j ≠ 2 := fun h => hj (h ▸ hq₂.trans hp₂.symm)
      by_contra hij
      have hcases : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → i ≠ j →
          i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
      have hne : (.inl p : Vertex short) ≠ .inl q :=
        fun h => hi (congrFun (Sum.inl.inj h).symm i)
      apply hs hp hv hne
      rcases hcases i j hi₂ hj₂ hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hb, hp₂, hq₂, Ne.symm hi, Ne.symm hj⟩
      · exact ⟨hb, hp₂, hq₂, Ne.symm hj, Ne.symm hi⟩
    · have unique (k : Fin 3) (h : coveredBy short (.inr (label short k (p k))) (.inr c)) :
          k = c.val.1 := by
        rcases h with e | ha
        · exact congrArg (fun d : Label short => d.val.1) (Sum.inr.inj e)
        · exact ha.1
      exact (unique i hi).trans (unique j hj).symm

theorem four_le_card {s : Finset (Vertex short)} (hs : (graph short).IsIndepSet s)
    (hd : (graph short).IsDominating s) : 4 ≤ s.card := by
  by_cases h : ∀ q : Word, .inl q ∈ s → short = true ∧ q 2 = false
  · obtain ⟨p, hp⟩ := exists_word short hs hd
    exact count_on_square short hs hd p hp h
  · obtain ⟨p, h⟩ := not_forall.mp h
    obtain ⟨hp, off⟩ := not_imp.mp h
    exact count_off_square short hs hd p hp off

theorem indep_domination : (graph short).indepDominationNumber = 4 := by
  have hw : 4 ∈ {n | ∃ s : Finset (Vertex short), (graph short).IsNIndepDominatingSet n s} :=
    ⟨witness short, witness_spec short⟩
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨s, hs⟩ := Nat.sInf_mem (Set.nonempty_of_mem hw)
  rw [← hs.card_eq]
  exact four_le_card short hs.isIndep hs.isDominating

theorem strict_violation :
    ((graph short).induce (↑(layer short)ᶜ : Set (Vertex short))).indepNum +
      2 * ((internalEdges (graph short) (layer short)).card / 3) <
        (graph short).indepDominationNumber := by
  rw [indep_domination, outside_indepNum, layer_edge_count]
  cases short <;> decide

/-- The conjectured inequality fails for a connected graph of order 31. -/
theorem conjecture422a_order31 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → Fintype.card α = 31 →
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      G.indepDominationNumber ≤
        (G.induce (↑Mᶜ : Set α)).indepNum + 2 * ((internalEdges G M).card / 3) := by
  intro h
  exact (strict_violation true).not_ge
    (h (Vertex true) (graph true) (graph_connected true) (card_vertex true))

/-- It also fails at order 32 with no edges in the maximum layer. -/
theorem conjecture422a_order32 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → Fintype.card α = 32 →
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      G.indepDominationNumber ≤
        (G.induce (↑Mᶜ : Set α)).indepNum + 2 * ((internalEdges G M).card / 3) := by
  intro h
  exact (strict_violation false).not_ge
    (h (Vertex false) (graph false) (graph_connected false) (card_vertex false))

/-- The original conjecture, with its quantifiers and bound unchanged. -/
theorem conjecture422a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      G.indepDominationNumber ≤
        (G.induce (↑Mᶜ : Set α)).indepNum + 2 * ((internalEdges G M).card / 3) := by
  intro h
  apply conjecture422a_order31
  intro α _ _ G _ hconn hcard
  exact h α G hconn (by rw [hcard]; decide)

end WrittenOnTheWallII.GraphConjecture422a
