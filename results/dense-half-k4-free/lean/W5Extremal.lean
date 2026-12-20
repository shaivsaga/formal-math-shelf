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
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weighted blow-ups and the extremal five-wheel

The edge count below is the one in the dense-half challenge. Each base edge
accounts for a Cartesian product of two cut fibers. This also gives a way
to turn an integer cut vector into an actual set of vertices.
-/
namespace Arxiv.«2611.07082»

open scoped Classical in
/-- The number of edges of `G` with both endpoints in `A`. -/
noncomputable def innerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

end Arxiv.«2611.07082»

namespace Game7.Round3

open Arxiv.«2611.07082»
open scoped Classical

/-- Label the `W` vertices by pairs of a base vertex and a position in its fiber. -/
noncomputable def weightedIndex {k W : ℕ} (w : Fin k → ℕ) (hw : ∑ i, w i = W) :
    Fin W ≃ (Σ i : Fin k, Fin (w i)) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hw])).symm

noncomputable def projection {k W : ℕ} (w : Fin k → ℕ) (hw : ∑ i, w i = W)
    (v : Fin W) : Fin k := (weightedIndex w hw v).1

/-- Two vertices are adjacent exactly when their base vertices are adjacent. -/
noncomputable def weightedBlowUp {k W : ℕ} (H : SimpleGraph (Fin k)) (w : Fin k → ℕ)
    (hw : ∑ i, w i = W) : SimpleGraph (Fin W) :=
  H.comap (projection w hw)

def fiberCount {k W : ℕ} (p : Fin W → Fin k) (A : Finset (Fin W)) (i : Fin k) : ℕ :=
  (A.filter fun v => p v = i).card

/-- Each unordered edge contributes the product of the labels of its endpoints. -/
noncomputable def edgeSum {k : ℕ} {R : Type} [CommSemiring R]
    (H : SimpleGraph (Fin k)) (a : Fin k → R) : R :=
  ∑ e ∈ H.edgeFinset, (e.map a).mul

/-- Select the first `a i` vertices in each fiber. -/
noncomputable def initialCut {k W : ℕ} (w : Fin k → ℕ) (hw : ∑ i, w i = W)
    (a : Fin k → ℕ) : Finset (Fin W) :=
  Finset.univ.filter fun v => (weightedIndex w hw v).2.val < a (projection w hw v)

/-- The rim is 0–1–2–3–4–0. Vertex 5 is the apex. -/
def wheelEdges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
   s(5, 0), s(5, 1), s(5, 2), s(5, 3), s(5, 4)}

def W5 : SimpleGraph (Fin 6) := SimpleGraph.fromEdgeSet ↑wheelEdges

def w5Weight {R : Type} [Semiring R] (m : R) (i : Fin 6) : R :=
  if i = 5 then 64 * m else 10 * m

/-- The size certificate used for the indexing equivalence. -/
theorem w5Total : ∀ m : ℕ, (∑ i, w5Weight m i) = 114 * m := by
  intro m
  simp [w5Weight, Fin.sum_univ_succ]
  ring

noncomputable def w5BlowUp (m : ℕ) : SimpleGraph (Fin (114 * m)) :=
  weightedBlowUp W5 (w5Weight m) (w5Total m)

/-- The witness consists of exactly the first `57*m` vertices of the apex fiber. -/
noncomputable def w5Cut (m : ℕ) : Finset (Fin (114 * m)) :=
  initialCut (w5Weight m) (w5Total m) (fun i => if i = 5 then 57 * m else 0)

def cycleQ {R : Type} [Semiring R] (x : Fin 6 → R) : R :=
  x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0

def rimMass {R : Type} [Semiring R] (x : Fin 6 → R) : R :=
  x 0 + x 1 + x 2 + x 3 + x 4

def w5Q {R : Type} [Semiring R] (x : Fin 6 → R) : R :=
  cycleQ x + x 5 * rimMass x

/-- The minimum, over balanced cuts, of the larger internal-edge count. -/
noncomputable def D {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {t : ℕ | ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
    max (innerEdges G A) (innerEdges G Aᶜ) = t}

/-- Every clique projects injectively, including when some fibers are empty. -/
private lemma cliqueFree_comap {k W r : ℕ} {H : SimpleGraph (Fin k)}
    (p : Fin W → Fin k) (hf : H.CliqueFree r) : (H.comap p).CliqueFree r := by
  intro s hs
  have ha : ∀ {x y : Fin W}, x ∈ s → y ∈ s → x ≠ y → H.Adj (p x) (p y) :=
    fun hx hy hne => hs.isClique hx hy hne
  have hi : Set.InjOn p ↑s := by
    intro x hx y hy he
    by_contra hne
    exact (ha hx hy hne).ne he
  apply hf (s.image p)
  refine ⟨?_, (Finset.card_image_of_injOn hi).trans hs.card_eq⟩
  intro i hi' j hj' hij
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj'
  exact ha hx hy (fun h => hij (congrArg p h))

/-- The projection can have arbitrary fibers. Over a base edge `s(i, j)`,
orient the lifted edge uniquely by putting its endpoint in fiber `i` first. -/
theorem innerEdges_comap :
    ∀ {k W : ℕ} (H : SimpleGraph (Fin k)) (p : Fin W → Fin k) (A : Finset (Fin W)),
      innerEdges (H.comap p) A = edgeSum H (fiberCount p A) := by
  intro k W H p A
  let T := (H.comap p).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A
  have hT (x y : Fin W) : s(x, y) ∈ T ↔ H.Adj (p x) (p y) ∧ x ∈ A ∧ y ∈ A := by
    simp only [T, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.comap_adj, Sym2.ball]
  have hmap : Set.MapsTo (Sym2.map p) ↑T ↑H.edgeFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact SimpleGraph.mem_edgeFinset.mpr
        ((SimpleGraph.mem_edgeSet (G := H)).mpr ((hT x y).mp he).1)
  change T.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmap, edgeSum]
  refine Finset.sum_congr rfl ?_
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij := (SimpleGraph.mem_edgeSet (G := H)).mp (SimpleGraph.mem_edgeFinset.mp he)
    rw [Sym2.map_mk, Sym2.mul_mk, fiberCount, fiberCount, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun z _ => s(z.1, z.2)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_product, Finset.mem_filter] at hxy
      rcases hxy with ⟨⟨hx, rfl⟩, hy, rfl⟩
      exact Finset.mem_filter.mpr ⟨(hT x y).mpr ⟨hij, hx, hy⟩, rfl⟩
    · rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv h
      simp only [Finset.mem_product, Finset.mem_filter] at hxy huv
      rcases Sym2.eq_iff.mp h with ⟨hxu, hyv⟩ | ⟨hxv, _⟩
      · exact Prod.ext hxu hyv
      · exact (hij.ne (hxy.1.2.symm.trans ((congrArg p hxv).trans huv.2.2))).elim
    · intro e he'
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨h, heq⟩ := Finset.mem_filter.mp he'
        obtain ⟨_, hx, hy⟩ := (hT x y).mp h
        rcases Sym2.eq_iff.mp heq with ⟨hxi, hyj⟩ | ⟨hxj, hyi⟩
        · exact ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hxi⟩,
            Finset.mem_filter.mpr ⟨hy, hyj⟩⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hy, hyi⟩,
            Finset.mem_filter.mpr ⟨hx, hxj⟩⟩, Sym2.eq_swap⟩

private lemma initialCut_counts {k W : ℕ} (w : Fin k → ℕ) (hw : ∑ i, w i = W)
    {a : Fin k → ℕ} (ha : ∀ i, a i ≤ w i) :
    fiberCount (projection w hw) (initialCut w hw a) = a := by
  funext i
  unfold fiberCount
  symm
  rw [← Fintype.card_fin (a i), ← Finset.card_univ]
  refine Finset.card_bij
    (fun j _ => (weightedIndex w hw).symm ⟨i, j.castLE (ha i)⟩) ?_ ?_ ?_
  · intro j _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · unfold projection
      rw [Equiv.apply_symm_apply]
      exact j.isLt
    · simp [projection]
  · intro j _ l _ h
    have h' := (weightedIndex w hw).symm.injective h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h'
    exact Fin.ext (congrArg (Fin.val (n := w i)) h')
  · intro v hv
    obtain ⟨⟨l, r⟩, rfl⟩ := (weightedIndex w hw).symm.surjective v
    obtain ⟨hv, hli⟩ := Finset.mem_filter.mp hv
    have hr := (Finset.mem_filter.mp hv).2
    unfold projection at hli hr
    rw [Equiv.apply_symm_apply] at hli hr
    subst i
    exact ⟨⟨r.val, hr⟩, Finset.mem_univ _, rfl⟩

private lemma fiberCount_add_compl {k W : ℕ} (w : Fin k → ℕ) (hw : ∑ i, w i = W)
    (A : Finset (Fin W)) (i : Fin k) :
    fiberCount (projection w hw) A i + fiberCount (projection w hw) Aᶜ i = w i := by
  have hfull : initialCut w hw w = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro x _
    exact (weightedIndex w hw x).2.isLt
  have h := congrFun (initialCut_counts w hw (a := w) (fun _ => le_rfl)) i
  rw [hfull] at h
  let F := Finset.univ.filter (fun x => projection w hw x = i)
  have hA : F.filter (fun x => x ∈ A) = A.filter (fun x => projection w hw x = i) := by
    ext x
    simp [F, and_comm]
  have hB : F.filter (fun x => x ∉ A) = Aᶜ.filter (fun x => projection w hw x = i) := by
    ext x
    simp [F, and_comm]
  unfold fiberCount
  rw [← hA, ← hB, Finset.card_filter_add_card_filter_not]
  exact h

/-- For every base, every total weight and every cut, this counts both sides
in the base graph. Conversely, all feasible integer profiles occur. -/
theorem weightedBlowUp_pullback :
    ∀ {k W : ℕ} (H : SimpleGraph (Fin k)) (w : Fin k → ℕ) (hw : ∑ i, w i = W),
      H.CliqueFree 4 →
      let G := weightedBlowUp H w hw
      let p := projection w hw
      G.CliqueFree 4 ∧
        (∀ A : Finset (Fin W),
          let a := fiberCount p A
          (∑ i, a i) = A.card ∧
          (∀ i, a i + fiberCount p Aᶜ i = w i) ∧
          innerEdges G A = edgeSum H a ∧
          innerEdges G Aᶜ = edgeSum H (fun i => w i - a i)) ∧
        (∀ a : Fin k → ℕ, (∀ i, a i ≤ w i) → fiberCount p (initialCut w hw a) = a) := by
  intro k W H w hw hf
  refine ⟨cliqueFree_comap _ hf, ?_, fun _ ha => initialCut_counts w hw ha⟩
  intro A
  have hc := fiberCount_add_compl w hw A
  refine ⟨?_, hc, innerEdges_comap H _ A, ?_⟩
  · symm
    exact Finset.card_eq_sum_card_fiberwise
      (f := projection w hw) (t := Finset.univ) (fun v _ => Finset.mem_univ _)
  · have hcomp : fiberCount (projection w hw) Aᶜ =
        fun i => w i - fiberCount (projection w hw) A i := by
      funext i
      exact Nat.eq_sub_of_add_eq' (hc i)
    rw [weightedBlowUp, innerEdges_comap, hcomp]

private lemma W5_edges : W5.edgeFinset = wheelEdges := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, W5,
      SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    have hnd : ∀ v : Fin 6, s(v, v) ∉ wheelEdges := by decide
    exact ⟨And.left, fun h => ⟨h, fun heq => hnd y (heq ▸ h)⟩⟩

/-- Removing the apex from a four-clique would leave three mutually adjacent rim vertices. -/
theorem W5_cliqueFree : W5.CliqueFree 4 := by
  intro S hs
  have h : 3 ≤ (S.erase 5).card := by
    simpa [hs.card_eq] using (Finset.pred_card_le_card_erase (s := S) (a := 5))
  obtain ⟨T, ht, hc⟩ := Finset.exists_subset_card_eq h
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
  have hx := Finset.mem_erase.mp (ht (show x ∈ ({x, y, z} : Finset (Fin 6)) by simp))
  have hy := Finset.mem_erase.mp (ht (show y ∈ ({x, y, z} : Finset (Fin 6)) by simp))
  have hz := Finset.mem_erase.mp (ht (show z ∈ ({x, y, z} : Finset (Fin 6)) by simp))
  have he : ∀ {u v : Fin 6}, u ∈ S → v ∈ S → u ≠ v → s(u, v) ∈ wheelEdges := by
    intro u v hu hv huv
    rw [← W5_edges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hs.isClique hu hv huv
  have htri : ∀ a b c : Fin 6, a ≠ 5 → b ≠ 5 → c ≠ 5 →
      s(a, b) ∈ wheelEdges → s(a, c) ∈ wheelEdges → s(b, c) ∉ wheelEdges := by decide
  exact htri x y z hx.1 hy.1 hz.1 (he hx.2 hy.2 hxy) (he hx.2 hz.2 hxz) (he hy.2 hz.2 hyz)

theorem w5BlowUp_cliqueFree : ∀ m : ℕ, (w5BlowUp m).CliqueFree 4 := by
  intro m
  exact cliqueFree_comap _ W5_cliqueFree

/-- Expand the ten edges of the wheel over any commutative semiring. -/
theorem w5_edgeSum : ∀ {R : Type} [CommSemiring R] (x : Fin 6 → R),
    edgeSum W5 x = w5Q x := by
  intro R _ x
  rw [edgeSum, W5_edges]
  simp [wheelEdges, w5Q, rimMass, cycleQ]
  ring

/-- A supporting inequality for the rim, with equality for the rim profile
`(t, 0, t, u, 0)` whenever `0 ≤ u ≤ t`. -/
theorem cycleQ_lower :
    ∀ (t : ℝ) (x : Fin 6 → ℝ), (∀ i, i ≠ 5 → 0 ≤ x i ∧ x i ≤ t) →
      t * (rimMass x - 2 * t) ≤ cycleQ x := by
  intro t x h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  unfold rimMass cycleQ
  -- One split at the sum of the two neighbors of vertex zero suffices.
  rcases le_total (x 1 + x 4) t with hs | hs
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h0.2) (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr h2.2) (sub_nonneg.mpr h3.2),
      mul_nonneg h1.1 h2.1, mul_nonneg h3.1 h4.1]
  · nlinarith only [mul_nonneg h0.1 (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.2),
      mul_nonneg (sub_nonneg.mpr h3.2) (sub_nonneg.mpr h4.2), mul_nonneg h2.1 h3.1]

private lemma wheel_small_rim {m : ℝ} {x : Fin 6 → ℝ} (hm : 0 ≤ m)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ w5Weight m i)
    (hbal : rimMass x + x 5 = 57 * m) (hsmall : rimMass x ≤ 25 * m) :
    ∀ g : ℝ, g ≤ rimMass x → g ≤ 25 * m - rimMass x →
      850 * m ^ 2 + 21 / 2 * m * g ≤ w5Q (w5Weight m - x) := by
  intro g hga hgb
  have h5 : x 5 = 57 * m - rimMass x := by linarith only [hbal]
  have hid : w5Q (w5Weight m - x) =
      850 * m ^ 2 + cycleQ x + rimMass x * (23 * m - rimMass x) := by
    simp [w5Q, cycleQ, rimMass, w5Weight, h5]
    ring
  rw [hid]
  have hm' : 0 ≤ 21 / 2 * m := by positivity
  rcases le_total (rimMass x) (20 * m) with h | h
  · have h0 := (hx 0).1
    have h1 := (hx 1).1
    have h2 := (hx 2).1
    have h3 := (hx 3).1
    have h4 := (hx 4).1
    have hn : 0 ≤ rimMass x := by unfold rimMass; positivity
    have he : 0 ≤ cycleQ x := by unfold cycleQ; positivity
    rcases le_total (rimMass x) (25 / 2 * m) with hmid | hmid
    · nlinarith only [he, mul_nonneg hn (sub_nonneg.mpr hmid),
        mul_le_mul_of_nonneg_left hga hm']
    · have h21 : rimMass x ≤ 21 * m := by linarith only [hm, h]
      nlinarith only [he, mul_nonneg (sub_nonneg.mpr hmid) (sub_nonneg.mpr h21),
        mul_le_mul_of_nonneg_left hgb hm']
  · have hcycle := cycleQ_lower (10 * m) x (fun i hi => by
      simpa [w5Weight, hi] using hx i)
    -- After using the rim inequality the surplus factors as (25m-a)(a-8m).
    have h37 : 37 / 2 * m ≤ rimMass x := by linarith only [hm, h]
    nlinarith only [hcycle, mul_nonneg (sub_nonneg.mpr hsmall) (sub_nonneg.mpr h37),
      mul_le_mul_of_nonneg_left hgb hm']

/-- The excess above the optimum controls the distance of the rim mass from
the three possible optimal masses `0`, `25*m`, and `50*m`. -/
theorem w5_quadratic_gap :
    ∀ (m : ℝ) (x : Fin 6 → ℝ), 0 ≤ m → (∀ i, 0 ≤ x i ∧ x i ≤ w5Weight m i) →
      (∑ i, x i) = 57 * m →
      850 * m ^ 2 + 21 / 2 * m *
        min (min (rimMass x) (50 * m - rimMass x)) |rimMass x - 25 * m| ≤
        max (w5Q x) (w5Q (w5Weight m - x)) := by
  intro m x hm hx hsum
  have hb : rimMass x + x 5 = 57 * m := by
    simpa [rimMass, Fin.sum_univ_succ, add_assoc] using hsum
  rcases le_total (rimMass x) (25 * m) with h | h
  · refine (wheel_small_rim hm hx hb h _ ?_ ?_).trans (le_max_right _ _)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact min_le_right _ _
  · have hc : ∀ i, 0 ≤ (w5Weight m - x) i ∧ (w5Weight m - x) i ≤ w5Weight m i :=
      fun i => ⟨sub_nonneg.mpr (hx i).2, sub_le_self _ (hx i).1⟩
    have hr : rimMass (w5Weight m - x) = 50 * m - rimMass x := by
      simp [rimMass, w5Weight]
      ring
    have hb' : rimMass (w5Weight m - x) + (w5Weight m - x) 5 = 57 * m := by
      rw [hr, Pi.sub_apply]
      change 50 * m - rimMass x + (64 * m - x 5) = 57 * m
      linarith only [hb]
    have hl := wheel_small_rim hm hc hb' (by linarith only [hr, h])
    rw [sub_sub_cancel, hr] at hl
    refine (hl _ ?_ ?_).trans (le_max_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (min_le_right _ _).trans (by linarith)

/-- The lower bound holds for every real balanced profile, at every nonnegative scale. -/
theorem w5_quadratic_lower :
    ∀ (m : ℝ) (x : Fin 6 → ℝ), 0 ≤ m → (∀ i, 0 ≤ x i ∧ x i ≤ w5Weight m i) →
      (∑ i, x i) = 57 * m →
      850 * m ^ 2 ≤ max (w5Q x) (w5Q (w5Weight m - x)) := by
  intro m x hm hx hsum
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  simp [w5Weight] at h0 h1 h2 h3 h4
  have hmass : 0 ≤ rimMass x ∧ rimMass x ≤ 50 * m := by
    unfold rimMass
    constructor <;> linarith
  have hg := le_min (le_min hmass.1 (sub_nonneg.mpr hmass.2)) (abs_nonneg (rimMass x - 25 * m))
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 21 / 2 * m) hg)).trans
    (w5_quadratic_gap m x hm hx hsum)

/-- An explicit optimum, including the degenerate scale zero. The real identity
uses multiplication so that it remains true when there are no vertices. -/
theorem w5_exact_upper :
    ∀ m : ℕ, ∃ A : Finset (Fin (114 * m)),
      A = w5Cut m ∧ A.card = 57 * m ∧ Aᶜ.card = 57 * m ∧
      |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      innerEdges (w5BlowUp m) A = 0 ∧ innerEdges (w5BlowUp m) Aᶜ = 850 * m ^ 2 ∧
      (innerEdges (w5BlowUp m) Aᶜ : ℝ) = (425 / 6498 : ℝ) * ((114 * m : ℕ) : ℝ) ^ 2 := by
  intro m
  let a : Fin 6 → ℕ := fun i => if i = 5 then 57 * m else 0
  have ha : ∀ i, a i ≤ w5Weight m i := by
    intro i
    unfold a w5Weight
    split <;> omega
  obtain ⟨_, hcuts, hrealize⟩ := weightedBlowUp_pullback W5 (w5Weight m) (w5Total m)
    W5_cliqueFree
  have hprof : fiberCount (projection (w5Weight m) (w5Total m)) (w5Cut m) = a :=
    hrealize a ha
  obtain ⟨hs, _, he, hf⟩ := hcuts (w5Cut m)
  rw [hprof] at hs he hf
  have hA : (w5Cut m).card = 57 * m := by
    rw [← hs]
    simp [a]
  have hB : (w5Cut m)ᶜ.card = 57 * m := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega
  have heA : innerEdges (w5BlowUp m) (w5Cut m) = 0 := by
    rw [w5BlowUp, he, w5_edgeSum]
    simp [a, w5Q, cycleQ, rimMass]
  have heB : innerEdges (w5BlowUp m) (w5Cut m)ᶜ = 850 * m ^ 2 := by
    rw [w5BlowUp, hf, w5_edgeSum]
    have hapex : 64 * m - 57 * m = 7 * m := by omega
    simp [a, w5Q, w5Weight, cycleQ, rimMass, hapex]
    ring
  refine ⟨w5Cut m, rfl, hA, hB, by rw [hA, hB]; simp, heA, heB, ?_⟩
  rw [heB]
  push_cast
  ring

private lemma cast_weight (m : ℕ) (i : Fin 6) :
    ((w5Weight m i : ℕ) : ℝ) = w5Weight (m : ℝ) i := by
  unfold w5Weight
  split <;> push_cast <;> rfl

private lemma cast_w5Q (a : Fin 6 → ℕ) :
    ((w5Q a : ℕ) : ℝ) = w5Q (fun i => (a i : ℝ)) := by
  simp [w5Q, cycleQ, rimMass]

/-- Every balanced cut of the actual graph obeys the lower bound. -/
theorem w5_exact_lower :
    ∀ (m : ℕ) (A : Finset (Fin (114 * m))), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 →
      850 * m ^ 2 ≤ max (innerEdges (w5BlowUp m) A) (innerEdges (w5BlowUp m) Aᶜ) := by
  intro m A hbal
  let a := fiberCount (projection (w5Weight m) (w5Total m)) A
  obtain ⟨hs, hc, he, hf⟩ :=
    (weightedBlowUp_pullback W5 (w5Weight m) (w5Total m) W5_cliqueFree).2.1 A
  have hs' : (∑ i, a i) = 57 * m := by
    have hsize := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at hsize
    rw [abs_le] at hbal
    exact hs.trans (by omega)
  have ha (i : Fin 6) : a i ≤ w5Weight m i := (Nat.le_add_right _ _).trans_eq (hc i)
  have hb : ∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ w5Weight (m : ℝ) i := by
    intro i
    rw [← cast_weight]
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (ha i)⟩
  have hsum : (∑ i, (a i : ℝ)) = 57 * (m : ℝ) := by
    rw [← Nat.cast_sum, hs']
    push_cast
    rfl
  have hh := w5_quadratic_lower m (fun i => (a i : ℝ)) (Nat.cast_nonneg _) hb hsum
  have hco : (fun i => ((w5Weight m i - a i : ℕ) : ℝ)) =
      w5Weight (m : ℝ) - (fun i => (a i : ℝ)) := by
    funext i
    rw [Nat.cast_sub (ha i), cast_weight, Pi.sub_apply]
  rw [w5BlowUp, he, hf, w5_edgeSum, w5_edgeSum]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_max, cast_w5Q, cast_w5Q, hco]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hh

/-- Exact value of the balanced bipartition minimum for all integer scales. -/
theorem w5BlowUp_D : ∀ m : ℕ, D (w5BlowUp m) = 850 * m ^ 2 := by
  intro m
  obtain ⟨A, _, _, _, hbal, he, hf, _⟩ := w5_exact_upper m
  have hwit : 850 * m ^ 2 ∈ {t : ℕ | ∃ B : Finset (Fin (114 * m)),
      |(B.card : ℤ) - (Bᶜ.card : ℤ)| ≤ 1 ∧
      max (innerEdges (w5BlowUp m) B) (innerEdges (w5BlowUp m) Bᶜ) = t} :=
    ⟨A, hbal, by rw [he, hf]; simp⟩
  refine le_antisymm (Nat.sInf_le hwit) ?_
  obtain ⟨B, hb, hmax⟩ := Nat.sInf_mem ⟨_, hwit⟩
  exact (w5_exact_lower m B hb).trans_eq hmax

/-- If rescaling a real vector gives an integer profile then the edge sums
differ by the square of the scale. The statement also covers empty bases. -/
private lemma scale_edgeSum {k : ℕ} (H : SimpleGraph (Fin k)) (d : ℝ)
    (x : Fin k → ℝ) (a : Fin k → ℕ) (hx : ∀ i, x i * d = (a i : ℝ)) :
    edgeSum H x * d ^ 2 = ((edgeSum H a : ℕ) : ℝ) := by
  unfold edgeSum
  rw [Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [Sym2.map_mk, Sym2.mul_mk, Sym2.map_mk, Sym2.mul_mk, Nat.cast_mul, ← hx, ← hx]
    ring

/-- A single real-profile certificate suffices for a uniform obstruction.
The scale is even, so every balanced cut has exactly half the vertices.
Setting `b = 425 / 6498` gives the negation from the Round 2 bridge. -/
theorem weighted_obstruction :
    ∀ {k W : ℕ} (H : SimpleGraph (Fin k)) (w : Fin k → ℕ), (∑ i, w i) = W → 0 < W →
      H.CliqueFree 4 → ∀ b c : ℝ, b < c →
      (∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ (w i : ℝ)) → 2 * (∑ i, x i) = (W : ℝ) →
        c * (W : ℝ) ^ 2 ≤ max (edgeSum H x) (edgeSum H (fun i => (w i : ℝ) - x i))) →
      ¬ (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
          (innerEdges G A : ℝ) ≤ (b + ε) * n ^ 2 ∧
          (innerEdges G Aᶜ : ℝ) ≤ (b + ε) * n ^ 2) := by
  intro k W H w hw hW hf b c hbc hlower hconj
  let ε := (c - b) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hbc]
  obtain ⟨N, hN⟩ := hconj ε hε
  let d := 2 * (N + 1)
  let v := fun i => w i * d
  have hv : (∑ i, v i) = W * d := by
    unfold v
    rw [← Finset.sum_mul, hw]
  have hd : 0 < d := by unfold d; omega
  have hd' : 0 < (d : ℝ) := by positivity
  have hlarge : N ≤ W * d := le_trans (show N ≤ d by unfold d; omega)
    (Nat.le_mul_of_pos_left d hW)
  obtain ⟨hG, hp, _⟩ := weightedBlowUp_pullback H v hv hf
  obtain ⟨A, hbal, hA, hB⟩ := hN (W * d) hlarge _ hG
  obtain ⟨hs, hc, he, he'⟩ := hp A
  let a := fiberCount (projection v hv) A
  let x := fun i => (a i : ℝ) / d
  have hhalf : 2 * A.card = W * d := by
    have htot := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at htot
    have heven : W * d = 2 * (W * (N + 1)) := by unfold d; ring
    rw [abs_le] at hbal
    omega
  have ha (i : Fin k) : a i ≤ v i := (Nat.le_add_right _ _).trans_eq (hc i)
  have hx (i : Fin k) : x i * d = (a i : ℝ) := div_mul_cancel₀ _ hd'.ne'
  have hbox (i : Fin k) : 0 ≤ x i ∧ x i ≤ (w i : ℝ) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hd'.le, (div_le_iff₀ hd').mpr ?_⟩
    simpa only [v, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (ha i)
  have hsum : 2 * (∑ i, x i) = (W : ℝ) := by
    apply mul_right_cancel₀ hd'.ne'
    rw [mul_assoc, Finset.sum_mul]
    simp_rw [hx]
    rw [← Nat.cast_sum, show (∑ i, a i) = A.card from hs]
    exact_mod_cast hhalf
  have hy (i : Fin k) : ((w i : ℝ) - x i) * d = ((v i - a i : ℕ) : ℝ) := by
    rw [sub_mul, hx, Nat.cast_sub (ha i)]
    simp only [v, Nat.cast_mul]
  have hlo := mul_le_mul_of_nonneg_right (hlower x hbox hsum) (sq_nonneg (d : ℝ))
  rw [max_mul_of_nonneg _ _ (sq_nonneg (d : ℝ)), scale_edgeSum H _ x a hx,
    scale_edgeSum H _ _ _ hy, mul_assoc, ← mul_pow, ← Nat.cast_mul] at hlo
  rw [he] at hA
  rw [he'] at hB
  have hstrict : b + ε < c := by dsimp [ε]; linarith only [hbc]
  have hpos : 0 < ((W * d : ℕ) : ℝ) ^ 2 := by positivity
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hstrict hpos)) (hlo.trans (max_le hA hB))

/-- Any smaller coefficient fails in the asymptotic statement. -/
theorem w5_asymptotic_sharp :
    ∀ b : ℝ, b < 425 / 6498 →
      ¬ (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
          (innerEdges G A : ℝ) ≤ (b + ε) * n ^ 2 ∧
          (innerEdges G Aᶜ : ℝ) ≤ (b + ε) * n ^ 2) := by
  intro b hb
  apply weighted_obstruction (W := 114) W5 (w5Weight 1) (w5Total 1) (by decide)
    W5_cliqueFree b (425 / 6498) hb
  intro x hx hsum
  have ht : ∀ i, 0 ≤ x i ∧ x i ≤ w5Weight (1 : ℝ) i := by
    intro i
    simpa only [cast_weight, Nat.cast_one] using hx i
  have hb' : (∑ i, x i) = 57 * (1 : ℝ) := by norm_num at hsum; linarith only [hsum]
  have h := w5_quadratic_lower 1 x (by norm_num) ht hb'
  rw [w5_edgeSum, w5_edgeSum]
  simp only [cast_weight, Nat.cast_one]
  norm_num at h ⊢
  exact h

end Game7.Round3
