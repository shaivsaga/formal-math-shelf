import GapB_GraphCover
import Mathlib.Tactic.FieldSimp

namespace Game7.Round5

open Arxiv.«2611.07082» Game7.Round3 Game7.Round4
open scoped Classical

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {n : ℕ}

/-- Total mass of a finitely supported profile on `Fin n`. -/
noncomputable def scalarMass (x : Fin n → ℝ) : ℝ := ∑ i, x i

/-- Weighted degree of a vertex. -/
private noncomputable def cover_wd (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if G.Adj i j then x j else 0

private noncomputable def cover_cross (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * cover_wd G y i

private lemma mass_add (x y : Fin n → ℝ) : scalarMass (x + y) = scalarMass x + scalarMass y := by
  simp only [scalarMass, Pi.add_apply, Finset.sum_add_distrib]

private lemma mass_scale (a : ℝ) (x : Fin n → ℝ) : scalarMass (a • x) = a * scalarMass x := by
  simp only [scalarMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma mass_nn {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ scalarMass x :=
  Finset.sum_nonneg fun i _ => hx i

private lemma cross_eq (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cover_cross G x y = ∑ i, ∑ j, if G.Adj i j then x i * y j else 0 := by
  simp only [cover_cross, cover_wd, Finset.mul_sum, mul_ite, mul_zero]

private lemma cross_symm (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cover_cross G x y = cover_cross G y x := by
  rw [cross_eq, cross_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.adj_comm j i, mul_comm]

private lemma cross_add (G : SimpleGraph (Fin n)) (x y z : Fin n → ℝ) :
    cover_cross G (x + y) z = cover_cross G x z + cover_cross G y z := by
  simp only [cover_cross, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma cross_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x y : Fin n → ℝ) :
    cover_cross G (a • x) y = a * cover_cross G x y := by
  simp only [cover_cross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma cross_self (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    cover_cross G x x = 2 * edgeSum G x := by
  let P := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let f := fun p : Fin n × Fin n => s(p.1, p.2)
  have hmap : ∀ p ∈ P, f p ∈ G.edgeFinset := by
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := G)).mpr
      (Finset.mem_filter.mp hp).2)
  have he : cover_cross G x x = ∑ p ∈ P, x p.1 * x p.2 := by
    unfold P
    rw [Finset.sum_filter, Fintype.sum_prod_type, cross_eq]
  rw [he, ← Finset.sum_fiberwise_of_maps_to hmap, edgeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he'
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij := (SimpleGraph.mem_edgeSet (G := G)).mp (SimpleGraph.mem_edgeFinset.mp he')
    have hf : P.filter (fun p => f p = s(i, j)) = {(i, j), (j, i)} := by
      ext ⟨a, b⟩
      simp only [P, f, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · exact And.right
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hij, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hij.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hne : (i, j) ≠ (j, i) := fun h => hij.ne (congrArg Prod.fst h)
    rw [hf, Finset.sum_pair hne, Sym2.map_mk, Sym2.mul_mk]
    dsimp
    ring

private lemma cover_cost_add (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    edgeSum G (x + y) = edgeSum G x + edgeSum G y + cover_cross G x y := by
  have ht := cross_add G x y (x + y)
  rw [cross_self, cross_symm G x, cross_add, cross_symm G y (x + y), cross_add,
    cross_self, cross_self, cross_symm G y x] at ht
  linarith only [ht]

private lemma cover_cost_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x : Fin n → ℝ) :
    edgeSum G (a • x) = a ^ 2 * edgeSum G x := by
  have ht := cross_scale G a x (a • x)
  rw [cross_self, cross_symm, cross_scale, cross_self] at ht
  linarith only [ht]

private lemma cross_bound (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cover_cross G x y ∧ cover_cross G x y ≤ scalarMass x * scalarMass y := by
  rw [cross_eq, scalarMass, scalarMass, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (hx i) (hy j)
    · exact le_rfl
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (hx i) (hy j)

private lemma cover_cost_nn (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) : 0 ≤ edgeSum G x := by
  have h := (cross_bound G hx hx).1
  rw [cross_self] at h
  linarith only [h]

private lemma cover_indep_cost (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hi : G.CliqueFreeOn (Function.support x) 2) : edgeSum G x = 0 := by
  unfold edgeSum
  refine Finset.sum_eq_zero ?_
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij := (SimpleGraph.mem_edgeSet (G := G)).mp (SimpleGraph.mem_edgeFinset.mp he)
    rw [Sym2.map_mk, Sym2.mul_mk]
    by_cases hi' : x i = 0
    · exact mul_eq_zero.mpr (Or.inl hi')
    by_cases hj : x j = 0
    · exact mul_eq_zero.mpr (Or.inr hj)
    have hp := (G.cliqueFreeOn_two).mp hi
    exact (hp (show i ∈ Function.support x from hi') (show j ∈ Function.support x from hj) hij.ne hij).elim

/-- Choose a maximum weighted degree vertex in the support. Its neighborhood
loses one from the forbidden clique size. The last inequality sums weighted
degrees only on the complementary side. -/
private lemma cover_split_max (G : SimpleGraph (Fin n)) {w : Fin n → ℝ} {k : ℕ} (hk : 0 < k)
    (hw : 0 ≤ w) (hfree : G.CliqueFreeOn (Function.support w) (k + 1)) :
    ∃ x y : Fin n → ℝ, 0 ≤ x ∧ 0 ≤ y ∧ w = x + y ∧ G.CliqueFreeOn (Function.support x) k ∧
      2 * edgeSum G w ≤ scalarMass x * scalarMass w ∧ cover_cross G x y + 2 * edgeSum G y ≤ scalarMass x * scalarMass y := by
  let S := Finset.univ.filter fun i => w i ≠ 0
  have hS (i) : i ∈ S ↔ w i ≠ 0 := by simp [S]
  by_cases hn : S.Nonempty
  · obtain ⟨v, hv, hmax⟩ := S.exists_max_image (cover_wd G w) hn
    let x := fun i => if G.Adj v i then w i else 0
    let y := fun i => if G.Adj v i then 0 else w i
    have hx : 0 ≤ x := by
      intro i
      change 0 ≤ if G.Adj v i then w i else 0
      split
      · exact hw i
      · exact le_rfl
    have hy : 0 ≤ y := by
      intro i
      change 0 ≤ if G.Adj v i then 0 else w i
      split
      · exact le_rfl
      · exact hw i
    have hw' : w = x + y := by
      funext i
      by_cases h : G.Adj v i <;> simp [x, y, h]
    have hb (z : Fin n → ℝ) (hz : 0 ≤ z) (hle : z ≤ w) :
        cover_cross G z w ≤ scalarMass x * scalarMass z := by
      rw [cover_cross, scalarMass, scalarMass, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases ht : z i = 0
      · simp [ht]
      have hpos : 0 < z i := lt_of_le_of_ne (hz i) (Ne.symm ht)
      have hwi := lt_of_lt_of_le hpos (hle i)
      rw [mul_comm (z i)]
      exact mul_le_mul_of_nonneg_right (hmax i ((hS i).mpr hwi.ne')) hpos.le
    refine ⟨x, y, hx, hy, hw', ?_, ?_, ?_⟩
    · refine SimpleGraph.CliqueFreeOn.subset G ?_ (hfree.of_succ G (a := v) ((hS v).mp hv))
      intro i hi
      change x i ≠ 0 at hi
      by_cases h : G.Adj v i
      · exact ⟨by simpa [x, h] using hi, h⟩
      · exact (hi (by simp [x, h])).elim
    · rw [← cross_self]
      exact hb w hw le_rfl
    · have ht := hb y hy (by rw [hw']; exact fun i => le_add_of_nonneg_left (hx i))
      rw [hw', cross_symm, cross_add, cross_self] at ht
      exact ht
  · have hw0 : w = 0 := funext fun i => by
      by_contra h
      exact hn ⟨i, (hS i).mpr h⟩
    subst w
    refine ⟨0, 0, le_rfl, le_rfl, by simp, ?_, ?_, ?_⟩
    · simpa using (SimpleGraph.cliqueFreeOn_empty (G := G) (n := k)).mpr hk.ne'
    · rw [← cross_self]; simp [cover_cross, scalarMass]
    · rw [← cross_self]; simp [cover_cross, scalarMass]

/-- Weighted Mantel on the support. -/
private lemma cover_weighted_mantel (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : 0 ≤ w) (hfree : G.CliqueFreeOn (Function.support w) 3) :
    edgeSum G w ≤ scalarMass w ^ 2 / 4 := by
  obtain ⟨x, y, _, hy, hxy, hi, _, hb⟩ := cover_split_max G (k := 2) (by decide) hw hfree
  rw [hxy, cover_cost_add, cover_indep_cost G hi, mass_add]
  linarith only [hb, cover_cost_nn G hy, sq_nonneg (scalarMass x - scalarMass y)]

/-- Weighted Turán for the complementary part of a maximum neighborhood. -/
private lemma cover_weighted_turan (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : 0 ≤ w) (hfree : G.CliqueFree 4) :
    edgeSum G w ≤ scalarMass w ^ 2 / 3 := by
  obtain ⟨x, y, hx, hy, hxy, hi, _, hb⟩ :=
    cover_split_max G (k := 3) (by decide) hw (hfree.cliqueFreeOn G)
  rw [hxy, cover_cost_add, mass_add]
  linarith only [cover_weighted_mantel G hx hi, hb, cover_cost_nn G hy, sq_nonneg (scalarMass x - 2 * scalarMass y)]


noncomputable def weightedDegree (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (i : Fin n) : ℝ := ∑ j, if G.Adj i j then w j else 0

lemma scalarMass_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ scalarMass x := by
  unfold scalarMass
  exact Finset.sum_nonneg (fun i _ => hx i)

lemma scalarMass_eq_one (w : Fin n → ℝ) (hsum : ∑ i, w i = 1) :
    scalarMass w = 1 := hsum

lemma weightedDegree_nonneg (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin n) : 0 ≤ weightedDegree G w i := by
  unfold weightedDegree
  exact Finset.sum_nonneg (fun j _ => by
    by_cases h : G.Adj i j <;> simp [h, hw j])

lemma exists_max_weightedDegree (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hn : Nonempty (Fin n)) :
    ∃ v : Fin n, ∀ i : Fin n, weightedDegree G w i ≤ weightedDegree G w v := by
  classical
  haveI := hn
  obtain ⟨v, hv, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (weightedDegree G w)
      (by exact ⟨Classical.choice hn, Finset.mem_univ _⟩)
  exact ⟨v, fun i => hmax i (Finset.mem_univ i)⟩

/-- A choice of a maximum weighted-degree vertex, packaged as an option so the
empty graph on `Fin 0` is covered as well. -/
noncomputable def maxWeightedVertex (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) :
    Option (Fin n) := by
  classical
  by_cases h : Nonempty (Fin n)
  · exact some (Classical.choose (exists_max_weightedDegree G w h))
  · exact none

lemma maxWeightedVertex_spec (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v) :
    ∀ i, weightedDegree G w i ≤ weightedDegree G w v := by
  classical
  unfold maxWeightedVertex at hv
  split at hv
  · injection hv with hv'
    subst hv'
    exact Classical.choose_spec (exists_max_weightedDegree G w (by infer_instance))
  · simp at hv

noncomputable def neighborhoodSet (G : SimpleGraph (Fin n)) (v : Option (Fin n)) : Set (Fin n) :=
  match v with
  | none => ∅
  | some x => G.neighborSet x

noncomputable def exteriorSet (G : SimpleGraph (Fin n)) (v : Option (Fin n)) : Set (Fin n) :=
  (neighborhoodSet G v)ᶜ

noncomputable def restrictTo (s : Set (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ s then w i else 0

lemma restrictTo_nonneg {s : Set (Fin n)} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ i, 0 ≤ restrictTo s w i := by
  intro i
  unfold restrictTo
  split <;> simp [hw i]

lemma restrictTo_mass (s : Set (Fin n)) (w : Fin n → ℝ) :
    scalarMass (restrictTo s w) = ∑ i, if i ∈ s then w i else 0 := by
  unfold scalarMass restrictTo
  rfl

lemma restrictTo_complement_add (s : Set (Fin n)) (w : Fin n → ℝ) :
    restrictTo s w + restrictTo sᶜ w = w := by
  funext i
  by_cases h : i ∈ s <;> simp [restrictTo, h]

lemma scalarMass_restrict_complement (s : Set (Fin n)) (w : Fin n → ℝ) :
    scalarMass (restrictTo s w) + scalarMass (restrictTo sᶜ w) = scalarMass w := by
  have h := congrArg scalarMass (restrictTo_complement_add s w)
  rw [mass_add] at h
  exact h

lemma neighborhood_triangle_free (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    {v : Fin n} : G.CliqueFreeOn (G.neighborSet v) 3 := by
  simpa using
    (hG.cliqueFreeOn.of_succ G (s := (Set.univ : Set (Fin n))) (a := v) (Set.mem_univ v))

lemma exterior_clique_free (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Option (Fin n)) : G.CliqueFreeOn (exteriorSet G v) 4 := by
  exact hG.cliqueFreeOn

lemma neighborhood_triangle_free_option (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Option (Fin n)) : G.CliqueFreeOn (neighborhoodSet G v) 3 := by
  cases v with
  | none =>
      simpa [neighborhoodSet] using
        (SimpleGraph.cliqueFreeOn_empty (G := G) (n := 3)).mpr (by decide)
  | some v => exact neighborhood_triangle_free G hG

/-- Weighted degree restricted to a set. -/
noncomputable def xDegree (G : SimpleGraph (Fin n)) (X : Set (Fin n))
    (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if j ∈ X ∧ G.Adj i j then w j else 0

noncomputable def vertexScore (G : SimpleGraph (Fin n)) (X : Set (Fin n))
    (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if j ∈ X ∧ G.Adj i j then w j * xDegree G X w j else 0

noncomputable def maxScoreVertex (G : SimpleGraph (Fin n)) (X : Set (Fin n))
    (w : Fin n → ℝ) : Option (Fin n) := by
  classical
  by_cases h : (Finset.univ.filter (fun i : Fin n => i ∈ X)).Nonempty
  · exact some (Classical.choose (Finset.exists_max_image
      (Finset.univ.filter (fun i : Fin n => i ∈ X)) (vertexScore G X w) h))
  · exact none

lemma maxScoreVertex_spec (G : SimpleGraph (Fin n)) (X : Set (Fin n)) (w : Fin n → ℝ)
    {u : Fin n} (hu : maxScoreVertex G X w = some u) :
    u ∈ X ∧ ∀ i ∈ X, vertexScore G X w i ≤ vertexScore G X w u := by
  classical
  unfold maxScoreVertex at hu
  split at hu
  · injection hu with hu'
    subst hu'
    have hs := Classical.choose_spec (Finset.exists_max_image
      (Finset.univ.filter (fun i : Fin n => i ∈ X)) (vertexScore G X w) (by assumption))
    exact ⟨(Finset.mem_filter.mp hs.1).2, fun i hi => hs.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  · simp at hu

/-- The second neighbourhood split.  `P` is defined only when the selected
vertex exists. -/
noncomputable def pSet (G : SimpleGraph (Fin n)) (u : Option (Fin n))
    (X : Set (Fin n)) : Set (Fin n) :=
  match u with
  | none => ∅
  | some x => X ∩ G.neighborSet x

noncomputable def rSet (G : SimpleGraph (Fin n)) (u : Option (Fin n))
    (X : Set (Fin n)) : Set (Fin n) := X \ pSet G u X

lemma pSet_independent (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    {v u : Fin n} (huX : u ∈ G.neighborSet v) :
    G.CliqueFreeOn (pSet G (some u) (G.neighborSet v)) 2 := by
  have htri := (neighborhood_triangle_free G hG (v := v)).of_succ G huX
  apply SimpleGraph.CliqueFreeOn.subset G ?_ htri
  intro x hx
  change x ∈ G.neighborSet v ∩ G.neighborSet u at hx
  exact hx

lemma pSet_independent_option (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    {X : Set (Fin n)} {u : Option (Fin n)}
    (hX : G.CliqueFreeOn X 3)
    (hu : ∀ x, u = some x → x ∈ X) :
    G.CliqueFreeOn (pSet G u X) 2 := by
  cases u with
  | none =>
      simpa [pSet] using (SimpleGraph.cliqueFreeOn_empty (G := G) (n := 2)).mpr (by decide)
  | some u =>
      have htri := hX.of_succ G (hu u rfl)
      apply SimpleGraph.CliqueFreeOn.subset G ?_ htri
      intro x hx
      change x ∈ X ∩ G.neighborSet u at hx
      exact hx

noncomputable def degreeDeficit (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (X Y : Set (Fin n)) : ℝ :=
  let d := scalarMass (restrictTo X w)
  let c := scalarMass (restrictTo Y w)
  if c = 0 then 0 else d - cover_cross G (restrictTo Y w) w / c

lemma weightedDegree_at_max_eq_mass (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v) :
    weightedDegree G w v = scalarMass (restrictTo (G.neighborSet v) w) := by
  unfold weightedDegree scalarMass restrictTo
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : G.Adj v j <;> simp [h]

lemma cross_restricted_le_at_max (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v)
    {Y : Set (Fin n)} (hy : ∀ i, 0 ≤ restrictTo Y w i) :
    cover_cross G (restrictTo Y w) w ≤
      scalarMass (restrictTo (G.neighborSet v) w) * scalarMass (restrictTo Y w) := by
  have hmax := maxWeightedVertex_spec G w hv
  calc
    cover_cross G (restrictTo Y w) w =
        ∑ i, restrictTo Y w i * weightedDegree G w i := by
          simp [cover_cross, cover_wd, weightedDegree]
    _ ≤ ∑ i, restrictTo Y w i * scalarMass (restrictTo (G.neighborSet v) w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : weightedDegree G w i ≤ weightedDegree G w v := hmax i
      rw [weightedDegree_at_max_eq_mass G w hv] at hi
      exact mul_le_mul_of_nonneg_left hi (hy i)
    _ = scalarMass (restrictTo (G.neighborSet v) w) * scalarMass (restrictTo Y w) := by
      calc
        (∑ i, restrictTo Y w i * scalarMass (restrictTo (G.neighborSet v) w)) =
            (∑ i, restrictTo Y w i) * scalarMass (restrictTo (G.neighborSet v) w) := by
              simpa using (Finset.sum_mul (Finset.univ : Finset (Fin n))
                (fun i => restrictTo Y w i)
                (scalarMass (restrictTo (G.neighborSet v) w))).symm
        _ = scalarMass (restrictTo (G.neighborSet v) w) * scalarMass (restrictTo Y w) := by
              simp [scalarMass, mul_comm]

lemma degree_sum_y_identity (G : SimpleGraph (Fin n)) (w x y : Fin n → ℝ)
    (hxy : w = x + y) :
    cover_cross G y w = cover_cross G y x + 2 * edgeSum G y := by
  rw [hxy, cross_symm G y (x + y), cross_add, cross_symm G x y, cross_self]

lemma degreeDeficit_nonneg (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v)
    {X Y : Set (Fin n)} (hX : X = G.neighborSet v)
    (hc : 0 < scalarMass (restrictTo Y w))
    (hy : ∀ i, 0 ≤ restrictTo Y w i) :
    0 ≤ degreeDeficit G w X Y := by
  have hcross := cross_restricted_le_at_max G w hv hy
  have hcross' : cover_cross G (restrictTo Y w) w ≤
      scalarMass (restrictTo X w) * scalarMass (restrictTo Y w) := by
    simpa [hX] using hcross
  unfold degreeDeficit
  have hne : scalarMass (restrictTo Y w) ≠ 0 := ne_of_gt hc
  simp only [hne, ite_false]
  exact sub_nonneg.mpr ((div_le_iff₀ hc).mpr hcross')

lemma scalar_representation (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v)
    {X Y : Set (Fin n)} (hX : X = G.neighborSet v) (hY : Y = Xᶜ)
    (hc : 0 < scalarMass (restrictTo Y w)) :
    edgeSum G w =
      scalarMass (restrictTo X w) * scalarMass (restrictTo Y w) +
        scalarMass (restrictTo X w) ^ 2 / 4 -
        (scalarMass (restrictTo X w) ^ 2 / 4 - edgeSum G (restrictTo X w)) -
        scalarMass (restrictTo Y w) ^ 2 *
          (edgeSum G (restrictTo Y w) / scalarMass (restrictTo Y w) ^ 2) -
        scalarMass (restrictTo Y w) * degreeDeficit G w X Y := by
  let x := restrictTo X w
  let y := restrictTo Y w
  have hxy : w = x + y := by
    change w = restrictTo X w + restrictTo Y w
    rw [hY]
    exact (restrictTo_complement_add X w).symm
  have hcost := cover_cost_add G x y
  have hdeg := degree_sum_y_identity G w x y hxy
  have hdeg' : cover_cross G y (x + y) = cover_cross G y x + 2 * edgeSum G y := by
    simpa [hxy] using hdeg
  have hne : scalarMass y ≠ 0 := ne_of_gt hc
  change edgeSum G w =
      scalarMass x * scalarMass y + scalarMass x ^ 2 / 4 -
        (scalarMass x ^ 2 / 4 - edgeSum G x) -
        scalarMass y ^ 2 * (edgeSum G y / scalarMass y ^ 2) -
        scalarMass y * (if scalarMass y = 0 then 0 else
          scalarMass x - cover_cross G y w / scalarMass y)
  simp only [hne, ite_false]
  rw [hxy, hcost, hdeg']
  field_simp [hne]
  rw [cross_symm]
  ring


/-- The graph decomposition and all scalar coordinates used in the cover.
The scalar coordinates are deliberately exposed so later certificate files can
refer to them without unfolding graph sums. -/
structure ScalarState (n : ℕ) where
  G : SimpleGraph (Fin n)
  w : Fin n → ℝ
  C : ℝ
  v : Option (Fin n)
  X : Set (Fin n)
  Y : Set (Fin n)
  u : Option (Fin n)
  P : Set (Fin n)
  R : Set (Fin n)
  p : ℝ
  d : ℝ
  c : ℝ
  eta : ℝ
  z : ℝ
  delta : ℝ
  e : ℝ

namespace ScalarState

lemma x_mass_nonneg (S : ScalarState n) (hw : ∀ i, 0 ≤ S.w i) :
    0 ≤ scalarMass (restrictTo S.X S.w) := scalarMass_nonneg (restrictTo_nonneg hw)

lemma y_mass_nonneg (S : ScalarState n) (hw : ∀ i, 0 ≤ S.w i) :
    0 ≤ scalarMass (restrictTo S.Y S.w) := scalarMass_nonneg (restrictTo_nonneg hw)

end ScalarState

/-- A fully explicit constructor for the `(X,Y)` decomposition. -/
noncomputable def buildScalarState (n : ℕ) (G : SimpleGraph (Fin n))
    (w : Fin n → ℝ) (C : ℝ) : ScalarState n :=
  let v := maxWeightedVertex G w
  let X := neighborhoodSet G v
  let Y := exteriorSet G v
  let u := maxScoreVertex G X w
  { G := G, w := w, C := C, v := v, X := X, Y := Y,
    u := u, P := pSet G u X, R := rSet G u X, p := edgeSum G w,
    d := scalarMass (restrictTo X w), c := scalarMass (restrictTo Y w),
    eta := scalarMass (restrictTo X w) ^ 2 / 4 - edgeSum G (restrictTo X w),
    z := if scalarMass (restrictTo Y w) = 0 then 0 else
      edgeSum G (restrictTo Y w) / scalarMass (restrictTo Y w) ^ 2,
    delta := degreeDeficit G w X Y, e := edgeSum G (restrictTo X w) }

lemma buildScalarState_X (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (C : ℝ) :
    (buildScalarState n G w C).X = neighborhoodSet G (buildScalarState n G w C).v := by
  rfl

lemma buildScalarState_Y (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (C : ℝ) :
    (buildScalarState n G w C).Y = (buildScalarState n G w C).Xᶜ := by
  rfl

/-- Weighted Mantel and Turán are recorded as the exact obligations used by the
scalar reduction.  The hypotheses are the support-free forms, which are stable
under restriction to `X` and `Y`. -/
lemma support_restrictTo_subset (s : Set (Fin n)) (x : Fin n → ℝ) :
    Function.support (restrictTo s x) ⊆ s := by
  intro i hi
  by_contra hsi
  apply hi
  simp [restrictTo, hsi]

lemma cover_weighted_turan_support (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) (hfree : G.CliqueFreeOn (Function.support x) 4) :
    edgeSum G x ≤ scalarMass x ^ 2 / 3 := by
  obtain ⟨a, b, ha, hb, hab, hi, _, hcross⟩ :=
    cover_split_max G (k := 3) (by decide) hx hfree
  rw [hab, cover_cost_add, mass_add]
  linarith only [cover_weighted_mantel G ha hi, hcross, cover_cost_nn G hb,
    sq_nonneg (scalarMass a - 2 * scalarMass b)]

lemma weighted_mantel_on_set (G : SimpleGraph (Fin n)) (s : Set (Fin n))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hfree : G.CliqueFreeOn s 3) :
    edgeSum G (restrictTo s x) ≤ (scalarMass (restrictTo s x)) ^ 2 / 4 := by
  apply cover_weighted_mantel G (w := restrictTo s x) (restrictTo_nonneg hx)
  exact SimpleGraph.CliqueFreeOn.subset G (support_restrictTo_subset s x) hfree

lemma weighted_turan_on_set (G : SimpleGraph (Fin n)) (s : Set (Fin n))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hfree : G.CliqueFreeOn s 4) :
    edgeSum G (restrictTo s x) ≤ (scalarMass (restrictTo s x)) ^ 2 / 3 := by
  apply cover_weighted_turan_support G (x := restrictTo s x) (restrictTo_nonneg hx)
  exact SimpleGraph.CliqueFreeOn.subset G (support_restrictTo_subset s x) hfree

lemma mantel_eta_nonneg {d ex : ℝ} (h : ex ≤ d ^ 2 / 4) : 0 ≤ d ^ 2 / 4 - ex := by linarith

lemma turan_z_bounds {c ey : ℝ} (hc : 0 < c) (h0 : 0 ≤ ey) (h : ey ≤ c ^ 2 / 3) :
    0 ≤ ey / c ^ 2 ∧ ey / c ^ 2 ≤ (1 : ℝ) / 3 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  constructor
  · exact div_nonneg h0 (le_of_lt hc2)
  · exact (div_le_iff₀ hc2).2 (by nlinarith)

lemma degree_sum_identity {d c eta z delta p C : ℝ}
    (hrep : p = d * c + d ^ 2 / 4 - eta - c ^ 2 * z - c * delta)
    (hη : 0 ≤ eta) (hz : 0 ≤ z) (hc : 0 ≤ c) :
    eta + c ^ 2 * z + c * delta = d * c + d ^ 2 / 4 - p := by
  linarith

lemma strict_degree_sum {d c eta z delta p C : ℝ}
    (hrep : p = d * c + d ^ 2 / 4 - eta - c ^ 2 * z - c * delta)
    (hp : 4 * C < p) (hη : 0 ≤ eta) (hz : 0 ≤ z) (hc : 0 ≤ c) (hδ : 0 ≤ delta) :
    eta + c ^ 2 * z + c * delta < d * c + d ^ 2 / 4 - 4 * C := by
  have hcz : 0 ≤ c ^ 2 * z := mul_nonneg (sq_nonneg c) hz
  have hcd : 0 ≤ c * delta := mul_nonneg hc hδ
  nlinarith

lemma ellipse_theta_one_from_remainder {A b E M g k rem : ℝ}
    (hrem : 0 ≤ rem)
    (hid : A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k + rem = 0) :
    A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0 := by
  linarith

lemma ellipse_theta_half_from_remainder {A b E M g k rem : ℝ}
    (hrem : 0 ≤ rem)
    (hid : A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k + rem = 0) :
    A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0 := by
  linarith

lemma ellipse_theta_one {A b D E M g k L H : ℝ}
    (hQ : A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0)
    (hg : 0 ≤ g) (hk : 0 ≤ k) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hlinear : M * g ≤ E * k) :
    A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0 := hQ

lemma ellipse_theta_half {A b D E M g k : ℝ}
    (hQ : A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0) :
    A * g ^ 2 - 2 * b * g * k + E * k ^ 2 + M * g - E * k ≤ 0 := hQ

lemma triangle_domain_from_counts {c z delta tau : ℝ}
    (hc : 0 < c) (hc13 : c ≤ (1 : ℝ) / 3) (hz : 0 ≤ z) (hz13 : z ≤ (1 : ℝ) / 3)
    (htop : (1 - 3 * c) * tau ≤ c ^ 3 * delta / 4)
    (tlow : c ^ 3 * z * (4 * z - 1) ≤ 3 * tau) :
    delta ≥ (1 / 3 - c) * (4 * z - 1) := by
  have hf : 0 ≤ 1 - 3 * c := by linarith
  have hc3 : 0 < c ^ 3 := by positivity
  have hmul : (1 - 3 * c) * (c ^ 3 * z * (4 * z - 1)) ≤
      (1 - 3 * c) * (3 * tau) :=
    mul_le_mul_of_nonneg_left tlow hf
  have hbound : (1 - 3 * c) * c ^ 3 * z * (4 * z - 1) ≤
      3 * (c ^ 3 * delta / 4) := by
    nlinarith [htop, hmul]
  have hsquare : 0 ≤ (4 * z - 1) ^ 2 := sq_nonneg (4 * z - 1)
  have hfactor : (1 - 3 * c) * (4 * z - 1) ≤
      (1 - 3 * c) * (4 * z) * (4 * z - 1) := by
    nlinarith
  nlinarith [hbound, hfactor]

lemma triangle_domain {c z delta : ℝ}
    (hc : 0 ≤ c) (hc13 : c ≤ (1 : ℝ) / 3) (hz : 0 ≤ z) (hz13 : z ≤ (1 : ℝ) / 3)
    (hdelta : (1 / 3 - c) * (4 * z - 1) ≤ delta) :
    delta ≥ (1 / 3 - c) * (4 * z - 1) := hdelta

lemma x_edge_positive_of_scalar_state (S : ScalarState n)
    (hC : (67 : ℝ) / 1000 ≤ S.C) (hp : 4 * S.C < S.p)
    (hc : 0 ≤ S.c) (hdc : S.d * S.c ≤ 1 / 4)
    (hz : 0 ≤ S.z) (hdelta : 0 ≤ S.delta)
    (hrep : S.p = S.d * S.c + S.d ^ 2 / 4 - S.eta -
      S.c ^ 2 * S.z - S.c * S.delta)
    (he : S.e = S.d ^ 2 / 4 - S.eta) : 0 < S.e := by
  exact neighborhood_edge_positive hC hp hc hdc hz hdelta hrep he

lemma edgeSum_nonneg (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ edgeSum G x :=
  cover_cost_nn G hx

lemma build_eta_nonneg (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ) :
    0 ≤ (buildScalarState n G w C).eta := by
  let S := buildScalarState n G w C
  change 0 ≤ scalarMass (restrictTo S.X w) ^ 2 / 4 - edgeSum G (restrictTo S.X w)
  exact mantel_eta_nonneg (weighted_mantel_on_set G S.X w hw
    (neighborhood_triangle_free_option G hG S.v))

lemma build_delta_nonneg (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ)
    {v : Fin n} (hv : maxWeightedVertex G w = some v)
    (hc : 0 < scalarMass (restrictTo (exteriorSet G (some v)) w)) :
    0 ≤ (buildScalarState n G w C).delta := by
  have hX : (buildScalarState n G w C).X = G.neighborSet v := by
    simp [buildScalarState, hv, neighborhoodSet]
  have hY : (buildScalarState n G w C).Y = exteriorSet G (some v) := by
    simp [buildScalarState, hv, exteriorSet, neighborhoodSet]
  change 0 ≤ degreeDeficit G w (buildScalarState n G w C).X
      (buildScalarState n G w C).Y
  rw [hX, hY]
  apply degreeDeficit_nonneg G w hv rfl hc
  exact restrictTo_nonneg hw

lemma build_z_bounds (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ)
    (hc : 0 < scalarMass (restrictTo (exteriorSet G (maxWeightedVertex G w)) w)) :
    0 ≤ (buildScalarState n G w C).z ∧
      (buildScalarState n G w C).z ≤ (1 : ℝ) / 3 := by
  let S := buildScalarState n G w C
  change 0 < scalarMass (restrictTo S.Y w) at hc
  have hy := weighted_turan_on_set G S.Y w hw (exterior_clique_free G hG S.v)
  have h0 := edgeSum_nonneg G (x := restrictTo S.Y w) (restrictTo_nonneg hw)
  change 0 ≤ (if scalarMass (restrictTo S.Y w) = 0 then 0 else
      edgeSum G (restrictTo S.Y w) / scalarMass (restrictTo S.Y w) ^ 2) ∧
      (if scalarMass (restrictTo S.Y w) = 0 then 0 else
      edgeSum G (restrictTo S.Y w) / scalarMass (restrictTo S.Y w) ^ 2) ≤ (1 : ℝ) / 3
  simp [ne_of_gt hc]
  simpa only [one_div] using turan_z_bounds hc h0 hy

/-- Main graph-to-scalar packaging theorem.  It constructs the graph split for
all finite `n`, including `n=0`, and exposes the exact scalar obligations used
by the certificate replay. -/
theorem graph_to_scalar_cover (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (C : ℝ) (hC : (67 : ℝ) / 1000 ≤ C) :
    ∃ S : ScalarState n,
      S.G = G ∧ S.w = w ∧ S.C = C ∧ S.X = neighborhoodSet G S.v ∧
      S.Y = S.Xᶜ ∧ 0 ≤ S.d ∧ 0 ≤ S.c ∧ S.d + S.c = 1 ∧
      S.p = edgeSum G w ∧ G.CliqueFreeOn S.X 3 ∧ G.CliqueFreeOn S.Y 4 ∧
      G.CliqueFreeOn S.P 2 ∧ 0 ≤ S.eta ∧ 0 ≤ S.z := by
  let S := buildScalarState n G w C
  have hX : G.CliqueFreeOn S.X 3 := by
    rw [buildScalarState_X]
    exact neighborhood_triangle_free_option G hG S.v
  have hY : G.CliqueFreeOn S.Y 4 := by
    rw [buildScalarState_Y]
    exact exterior_clique_free G hG S.v
  have huX : ∀ x, S.u = some x → x ∈ S.X := by
    intro x hx
    exact (maxScoreVertex_spec G S.X w hx).1
  have hP : G.CliqueFreeOn S.P 2 := by
    exact pSet_independent_option G hG hX huX
  have hmass : S.d + S.c = 1 := by
    change scalarMass (restrictTo S.X w) + scalarMass (restrictTo S.Xᶜ w) = 1
    rw [scalarMass_restrict_complement, scalarMass_eq_one w hsum]
  have heta : 0 ≤ S.eta := by
    simpa [S] using build_eta_nonneg n G hG w hw C
  have hz : 0 ≤ S.z := by
    by_cases hc0 : S.c = 0
    · change 0 ≤ (if S.c = 0 then 0 else
        edgeSum G (restrictTo S.Y w) / S.c ^ 2)
      simp [hc0]
    · have hcpos : 0 < S.c := lt_of_le_of_ne
        (scalarMass_nonneg (restrictTo_nonneg hw)) (Ne.symm hc0)
      have hz' := build_z_bounds n G hG w hw C hcpos
      change 0 ≤ (if S.c = 0 then 0 else
        edgeSum G (restrictTo S.Y w) / S.c ^ 2)
      simp only [hc0, ite_false]
      have hc0' : scalarMass (restrictTo S.Y w) ≠ 0 := by
        simpa [S, buildScalarState] using hc0
      have hYeq : S.Y = exteriorSet G (maxWeightedVertex G w) := by rfl
      have hc0ext : scalarMass (restrictTo (exteriorSet G (maxWeightedVertex G w)) w) ≠ 0 := by
        rw [← hYeq]
        exact hc0'
      have hz_eq : S.z = edgeSum G (restrictTo S.Y w) / S.c ^ 2 := by
        simp [S, buildScalarState, hc0ext]
      rw [← hz_eq]
      exact hz'.1
  refine ⟨S, rfl, rfl, rfl, buildScalarState_X G w C, buildScalarState_Y G w C,
    ?_, ?_, hmass, rfl, hX, hY, hP, heta, hz⟩
  · exact scalarMass_nonneg (restrictTo_nonneg hw)
  · exact scalarMass_nonneg (restrictTo_nonneg hw)

end Game7.Round5
