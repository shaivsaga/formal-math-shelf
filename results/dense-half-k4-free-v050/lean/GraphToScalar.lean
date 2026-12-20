import SharedScalarState
import GapB_FullCover
import r5_algebra

/-!
# From a failing fractional bisection to the scalar certificate domain

All profiles are on the original vertex type. Restriction sets the other
coordinates to zero, so a maximum over the support, degree estimates, and
weighted double counts also apply when some of the original weights vanish.
-/

namespace Game7.FinalClosure

open Game7.Round3
open Game7.Round5 hiding ScalarState C_cert C_cert_lower
open scoped Classical

noncomputable section
namespace Reduction

variable {n : ℕ}

local notation "mass" => scalarMass
local notation "deg" => weightedDegree

/-- The failure hypothesis, with both parts of the bisection in the original units. -/
private def Fails (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) → 2 * (∑ i, x i) = 1 →
    C_cert < max (edgeSum G x) (edgeSum G (fun i => w i - x i))

private lemma threshold : (1 : ℝ) / 16 < C_cert := C_ext_lower.trans C_ext_lt_C_cert

/-! ## Weighted sums and the symmetric edge form -/

private lemma mass_add (x y : Fin n → ℝ) : mass (x + y) = mass x + mass y := by
  simp only [scalarMass, Pi.add_apply, Finset.sum_add_distrib]

private lemma mass_scale (a : ℝ) (x : Fin n → ℝ) : mass (a • x) = a * mass x := by
  simp only [scalarMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma restrict_le {x : Fin n → ℝ} (hx : 0 ≤ x) (S : Set (Fin n)) :
    restrictTo S x ≤ x := by
  intro i
  change (if i ∈ S then x i else 0) ≤ x i
  split
  · exact le_rfl
  · exact hx i

private lemma deg_add (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) (i : Fin n) :
    deg G (x + y) i = deg G x i + deg G y i := by
  unfold weightedDegree
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j <;> simp [h]

private lemma mass_neighbors (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    mass (restrictTo (G.neighborSet i) x) = deg G x i := by
  simp only [scalarMass, restrictTo, SimpleGraph.mem_neighborSet, weightedDegree]

/-- The directed edge sum with potentially different weights on the two ends. -/
private def mix (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * deg G y i

private lemma mix_eq (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    mix G x y = ∑ i, ∑ j, if G.Adj i j then x i * y j else 0 := by
  simp only [mix, weightedDegree, Finset.mul_sum, mul_ite, mul_zero]

private lemma mix_symm (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    mix G x y = mix G y x := by
  rw [mix_eq, mix_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.adj_comm j i, mul_comm]

private lemma mix_add (G : SimpleGraph (Fin n)) (x y z : Fin n → ℝ) :
    mix G (x + y) z = mix G x z + mix G y z := by
  simp only [mix, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma mix_add_right (G : SimpleGraph (Fin n)) (x y z : Fin n → ℝ) :
    mix G x (y + z) = mix G x y + mix G x z := by
  simp only [mix, deg_add, mul_add, Finset.sum_add_distrib]

private lemma mix_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x y : Fin n → ℝ) :
    mix G (a • x) y = a * mix G x y := by
  simp only [mix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma mix_scale_right (G : SimpleGraph (Fin n)) (a : ℝ) (x y : Fin n → ℝ) :
    mix G x (a • y) = a * mix G x y := by
  rw [mix_symm, mix_scale, mix_symm G y]

private lemma mix_self (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    mix G x x = 2 * edgeSum G x := by
  have h := degree_sum_y_identity G x 0 x (zero_add x).symm
  change mix G x x = mix G x 0 + 2 * edgeSum G x at h
  have hz : mix G x 0 = 0 := by simp [mix, weightedDegree]
  rwa [hz, zero_add] at h

private lemma cost_add (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    edgeSum G (x + y) = edgeSum G x + edgeSum G y + mix G x y := by
  have h := mix_self G (x + y)
  rw [mix_add, mix_add_right, mix_add_right, mix_self, mix_self, mix_symm G y] at h
  linarith only [h]

private lemma cost_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x : Fin n → ℝ) :
    edgeSum G (a • x) = a ^ 2 * edgeSum G x := by
  have h := mix_self G (a • x)
  rw [mix_scale, mix_scale_right, mix_self] at h
  linarith only [h]

private lemma mix_bounds (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mix G x y ∧ mix G x y ≤ mass x * mass y := by
  rw [mix_eq, scalarMass, scalarMass, Finset.sum_mul]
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

private lemma sum_bound {u f : Fin n → ℝ} {t : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, u i ≠ 0 → f i ≤ t) : (∑ i, u i * f i) ≤ mass u * t := by
  rw [scalarMass, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : u i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (h i hi) (hu i)

private lemma mantel (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} {S : Set (Fin n)}
    (hx : 0 ≤ x) (hs : Function.support x ⊆ S) (hf : G.CliqueFreeOn S 3) :
    edgeSum G x ≤ mass x ^ 2 / 4 := by
  have he : restrictTo S x = x := by
    funext i
    by_cases hi : x i = 0
    · simp [restrictTo, hi]
    · simp [restrictTo, hs hi]
  simpa only [he] using weighted_mantel_on_set G S x hx hf

/-- Weighted Cauchy in a form that keeps all later moment calculations polynomial. -/
private lemma moment_bound {x : Fin n → ℝ} (hx : 0 ≤ x) (hm : 0 < mass x)
    (f : Fin n → ℝ) :
    (∑ i, x i * f i) ^ 2 ≤ mass x * ∑ i, x i * f i ^ 2 := by
  let m := mass x
  let t := ∑ i, x i * f i
  have h : 0 ≤ ∑ i, (m ^ 2 * (x i * f i ^ 2) - (2 * m * t) * (x i * f i) +
      x i * t ^ 2) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h0 := mul_nonneg (hx i) (sq_nonneg (m * f i - t))
    linarith only [h0]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul] at h
  change 0 ≤ m ^ 2 * (∑ i, x i * f i ^ 2) - 2 * m * t * t + m * t ^ 2 at h
  change t ^ 2 ≤ m * ∑ i, x i * f i ^ 2
  apply le_of_mul_le_mul_left _ (show 0 < m from hm)
  linarith only [h]

private lemma dense {G : SimpleGraph (Fin n)} {w : Fin n → ℝ} (hw : 0 ≤ w)
    (hsum : mass w = 1) (hf : Fails G w) : 4 * C_cert < edgeSum G w := by
  let x := (1 / 2 : ℝ) • w
  have hx (i : Fin n) : 0 ≤ x i ∧ x i ≤ w i := by
    change 0 ≤ 1 / 2 * w i ∧ 1 / 2 * w i ≤ w i
    constructor <;> linarith only [show 0 ≤ w i from hw i]
  have hxsum : 2 * mass x = 1 := by rw [mass_scale, hsum]; norm_num
  have eq : (fun i => w i - x i) = x := by
    funext i
    change w i - 1 / 2 * w i = 1 / 2 * w i
    ring
  have hb := hf x hx hxsum
  rw [eq, max_self, cost_scale] at hb
  linarith only [hb]

/-! ## The maximum-degree split -/

private structure First (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (X : Set (Fin n)) (x y : Fin n → ℝ) (z δ : ℝ) : Prop where
  hx : 0 ≤ x
  hy : 0 ≤ y
  split : w = x + y
  total : mass x + mass y = 1
  support : Function.support x ⊆ X
  free : G.CliqueFreeOn X 3
  small : mass y < 1 / 2
  pos : 0 < mass y
  maxDeg : ∀ i, y i ≠ 0 → deg G w i ≤ mass x
  eta : 0 ≤ mass x ^ 2 / 4 - edgeSum G x
  inside : 0 < edgeSum G x
  outside : edgeSum G y = mass y ^ 2 * z
  zBox : 0 ≤ z ∧ z ≤ 1 / 3
  deficit : mass y * δ = mass x * mass y - mix G y w
  nonneg : 0 ≤ δ
  cost : edgeSum G w = mass x * mass y + edgeSum G x - mass y ^ 2 * z - mass y * δ

private lemma first_split {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {w : Fin n → ℝ} (hw : 0 ≤ w) (hsum : mass w = 1) (hp : 4 * C_cert < edgeSum G w) :
    ∃ X x y z δ, First G w X x y z δ := by
  let S := Finset.univ.filter fun i => 0 < w i
  have hS (i : Fin n) : i ∈ S ↔ 0 < w i := by simp [S]
  have hn : S.Nonempty := by
    by_contra h
    have hzero : mass w = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm (le_of_not_gt fun hpos => h ⟨i, (hS i).mpr hpos⟩) (hw i)
    linarith only [hsum, hzero]
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image (deg G w) hn
  let X := G.neighborSet v
  let x := restrictTo X w
  let y := restrictTo Xᶜ w
  let c := mass y
  let d := mass x
  have hwv := (hS v).mp hv
  have hvd : d = deg G w v := mass_neighbors G w v
  have hx : 0 ≤ x := restrictTo_nonneg hw
  have hy : 0 ≤ y := restrictTo_nonneg hw
  have hxy : w = x + y := (restrictTo_complement_add X w).symm
  have hsum' : d + c = 1 := (mass_add x y).symm.trans ((congrArg scalarMass hxy.symm).trans hsum)
  have hc : 0 < c := by
    have hev : y v = w v := by simp [y, X, restrictTo]
    exact (hwv.trans_eq hev.symm).trans_le (Finset.single_le_sum (f := y)
      (fun i _ => hy i) (Finset.mem_univ v))
  have hdom {u : Fin n → ℝ} (hu : 0 ≤ u) (hle : u ≤ w) (i : Fin n) (hi : u i ≠ 0) :
      deg G w i ≤ d := by
    have hpos := (lt_of_le_of_ne (show 0 ≤ u i from hu i) (Ne.symm hi)).trans_le (hle i)
    exact (hmax i ((hS i).mpr hpos)).trans_eq hvd.symm
  have hbound {u : Fin n → ℝ} (hu : 0 ≤ u) (hle : u ≤ w) : mix G u w ≤ d * mass u := by
    rw [mul_comm d]
    exact sum_bound (f := deg G w) hu (hdom hu hle)
  have hdeg := hbound hw le_rfl
  rw [mix_self, hsum, mul_one] at hdeg
  have hsmall : c < 1 / 2 := by linarith only [hdeg, hp, threshold, hsum']
  have hfree : G.CliqueFreeOn X 3 := neighborhood_triangle_free G hG
  have hsub := support_restrictTo_subset X w
  let η := d ^ 2 / 4 - edgeSum G x
  have hη : 0 ≤ η := mantel_eta_nonneg (mantel G hx hsub hfree)
  let z := edgeSum G y / c ^ 2
  have hz : 0 ≤ z ∧ z ≤ 1 / 3 := turan_z_bounds hc (edgeSum_nonneg G hy)
    (cover_weighted_turan_support G hy (hG.cliqueFreeOn G))
  have hey : edgeSum G y = c ^ 2 * z := (mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')).symm
  let δ := (d * c - mix G y w) / c
  have hle : y ≤ w := restrict_le hw _
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (hbound hy hle)) hc.le
  have hdef : c * δ = d * c - mix G y w := mul_div_cancel₀ _ hc.ne'
  have he : edgeSum G w = d * c + edgeSum G x - c ^ 2 * z - c * δ := by
    rw [hdef, hxy, cost_add, mix_add_right, mix_self, mix_symm G y x, hey]
    ring
  have hdc : d * c ≤ 1 / 4 := by
    rw [show d = 1 - c by linarith only [hsum']]
    linarith only [sq_nonneg (c - 1 / 2)]
  have hrep : edgeSum G w = d * c + d ^ 2 / 4 - η - c ^ 2 * z - c * δ := by
    unfold η
    linarith only [he]
  have hpos : 0 < edgeSum G x := neighborhood_edge_positive C_cert_lower hp hc.le hdc
    hz.1 hδ hrep (by unfold η; ring)
  exact ⟨X, x, y, z, δ, hx, hy, hxy, hsum', hsub, hfree, hsmall, hc, hdom hy hle,
    hη, hpos, hey, hz, hdef, hδ, he⟩

/-! ## Degree moments on directed edges

The same double count gives an upper bound on a triangle-free part and a
lower bound on the common-neighbor count on the exterior.
-/

private def pairs (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (F : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then x i * x j * F i j else 0

private lemma pairs_mono (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x)
    {F H : Fin n → Fin n → ℝ}
    (hle : ∀ i j, x i ≠ 0 → x j ≠ 0 → G.Adj i j → F i j ≤ H i j) :
    pairs G x F ≤ pairs G x H := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : x i = 0
  · simp [hi]
  by_cases hj : x j = 0
  · simp [hj]
  split
  · exact mul_le_mul_of_nonneg_left (hle i j hi hj ‹_›) (mul_nonneg (hx i) (hx j))
  · exact le_rfl

private lemma pairs_add (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (F H : Fin n → Fin n → ℝ) :
    pairs G x (fun i j => F i j + H i j) = pairs G x F + pairs G x H := by
  simp only [pairs, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j <;> simp [hij]

private lemma pairs_const (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (a : ℝ) :
    pairs G x (fun _ _ => a) = 2 * edgeSum G x * a := by
  rw [← mix_self, mix_eq]
  simp only [pairs, Finset.sum_mul, ite_mul, zero_mul]

private lemma pairs_degrees (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    pairs G x (fun i j => deg G x i + deg G x j) = 2 * ∑ i, x i * deg G x i ^ 2 := by
  have hswap : pairs G x (fun _ j => deg G x j) = pairs G x (fun i _ => deg G x i) := by
    unfold pairs
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.adj_comm j i, mul_comm (x j)]
  rw [pairs_add, hswap, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, ← mul_assoc]
  conv_rhs =>
    lhs
    rw [weightedDegree, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j <;> simp [hij]

private lemma no_triangle {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    (hfree : G.CliqueFreeOn S 3) {i j k : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : G.Adj i j) (hik : G.Adj i k) (hjk : G.Adj j k) : False :=
  G.cliqueFreeOn_two.mp (hfree.of_succ G hi) ⟨hj, hij⟩ ⟨hk, hik⟩ hjk.ne hjk

private lemma triangle_free_moment (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) (hfree : G.CliqueFreeOn (Function.support x) 3) :
    (∑ i, x i * deg G x i ^ 2) ≤ mass x * edgeSum G x := by
  have h : pairs G x (fun i j => deg G x i + deg G x j) ≤ pairs G x (fun _ _ => mass x) := by
    refine pairs_mono G hx ?_
    intro i j hi hj hij
    unfold weightedDegree scalarMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : x k = 0
    · simp [hk]
    by_cases hik : G.Adj i k
    · have hjk : ¬ G.Adj j k := no_triangle hfree hi hj hk hij hik
      simp [hik, hjk]
    by_cases hjk : G.Adj j k <;> simp [hik, hjk, show 0 ≤ x k from hx k]
  rw [pairs_degrees, pairs_const] at h
  linarith only [h]

private def common (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  deg G (restrictTo (G.neighborSet i) x) j

private lemma common_lower (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x)
    (i j : Fin n) : deg G x i + deg G x j ≤ mass x + common G x i j := by
  unfold common weightedDegree scalarMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;>
    simp [restrictTo, hi, hj, show 0 ≤ x k from hx k]

/-- Sum the common-neighbor lower bound over directed edges, then apply
weighted Cauchy to the first degree moment, which equals twice the edge mass. -/
private lemma triangle_lower (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x)
    {c z : ℝ} (hc : 0 < c) (hm : mass x = c) (he : edgeSum G x = c ^ 2 * z) :
    2 * c ^ 3 * z * (4 * z - 1) ≤ pairs G x (common G x) := by
  have h : pairs G x (fun i j => deg G x i + deg G x j) ≤
      pairs G x (fun i j => mass x + common G x i j) :=
    pairs_mono G hx (fun i j _ _ _ => common_lower G hx i j)
  rw [pairs_degrees, pairs_add, pairs_const, hm, he] at h
  have hcs := moment_bound hx (hc.trans_eq hm.symm) (deg G x)
  change mix G x x ^ 2 ≤ mass x * ∑ i, x i * deg G x i ^ 2 at hcs
  rw [mix_self, hm, he] at hcs
  apply le_of_mul_le_mul_left _ hc
  linarith only [hcs, mul_le_mul_of_nonneg_left h hc.le]

/-! ## Ordered triangles and the exterior deficit -/

/-- The profile is already zero off the exterior. Each undirected triangle
appears with all six orderings. -/
private def triWeight (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  if G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then x i * x j * x k else 0

private def triples (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (F : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, triWeight G x i j k * F i j k

private lemma triples_const (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (a : ℝ) :
    triples G x (fun _ _ _ => a) = pairs G x (common G x) * a := by
  unfold triples pairs
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j
  · simp only [hij, ite_true, common, weightedDegree, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;>
      simp [triWeight, restrictTo, hij, hik, hjk]
  · simp [triWeight, hij]

private lemma triples_first (G : SimpleGraph (Fin n)) (x f : Fin n → ℝ) :
    triples G x (fun i _ _ => f i) =
      ∑ i, x i * f i * (2 * edgeSum G (restrictTo (G.neighborSet i) x)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mix_self, mix_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hij : G.Adj i j <;> by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;>
    simp [triWeight, restrictTo, hij, hik, hjk]
  ring

private lemma triples_vertex_sum (G : SimpleGraph (Fin n)) (x f : Fin n → ℝ) :
    triples G x (fun i j k => f i + f j + f k) = 3 * triples G x (fun i _ _ => f i) := by
  have h₂ : triples G x (fun _ j _ => f j) = triples G x (fun i _ _ => f i) := by
    unfold triples
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    unfold triWeight
    rw [G.adj_comm j i, mul_comm (x j)]
    simp only [and_comm]
  have h₃ : triples G x (fun _ _ k => f k) = triples G x (fun _ j _ => f j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold triWeight
    rw [G.adj_comm k j, mul_right_comm (x i)]
    simp only [and_left_comm]
  unfold triples at h₂ h₃ ⊢
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [h₂, h₃]

private lemma triangle_degree {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {w : Fin n → ℝ} (hw : 0 ≤ w) (hsum : mass w = 1)
    {i j k : Fin n} (hij : G.Adj i j) (hik : G.Adj i k) (hjk : G.Adj j k) :
    deg G w i + deg G w j + deg G w k ≤ 2 := by
  calc
    _ ≤ ∑ l, 2 * w l := by
      unfold weightedDegree
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have hn : ¬ (G.Adj i l ∧ G.Adj j l ∧ G.Adj k l) := by
        rintro ⟨hil, hjl, hkl⟩
        exact no_triangle (neighborhood_triangle_free G hG (v := l))
          hil.symm hjl.symm hkl.symm hij hik hjk
      by_cases hi : G.Adj i l <;> by_cases hj : G.Adj j l <;> by_cases hk : G.Adj k l <;>
        simp only [hi, hj, hk, ite_true, ite_false, true_and, not_true_eq_false] at hn ⊢ <;>
        first | exact hn.elim | linarith only [show 0 ≤ w l from hw l]
    _ = 2 := by rw [← Finset.mul_sum, show ∑ l, w l = 1 from hsum, mul_one]

/-- Each triangle has total deficit at least 1 − 3c. Charging each deficit
to its vertex leaves twice the edge mass in that vertex's exterior neighborhood. -/
private lemma triangle_upper {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {w y : Fin n → ℝ} (hw : 0 ≤ w) (hsum : mass w = 1) (hy : 0 ≤ y)
    {d c δ : ℝ} (hm : mass y = c) (hd : d + c = 1)
    (hmax : ∀ i, y i ≠ 0 → deg G w i ≤ d) (hδ : c * δ = d * c - mix G y w) :
    (1 - 3 * c) * pairs G y (common G y) ≤ 3 * (c ^ 2 / 2) * (c * δ) := by
  let q := fun i => d - deg G w i
  have hcount : triples G y (fun _ _ _ => 1 - 3 * c) ≤
      triples G y (fun i j k => q i + q j + q k) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => ?_
    unfold triWeight
    split
    · rename_i h
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (hy i) (hy j)) (hy k))
      unfold q
      linarith only [hd, triangle_degree hG hw hsum h.1 h.2.1 h.2.2]
    · simp
  have hqsum : (∑ i, y i * q i) = c * δ := by
    simp only [q, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change mass y * d - mix G y w = c * δ
    rw [hδ, hm, mul_comm c d]
  have hweight (i : Fin n) : 0 ≤ y i * q i := by
    by_cases h : y i = 0
    · simp [h]
    exact mul_nonneg (hy i) (sub_nonneg.mpr (hmax i h))
  have hlink (i : Fin n) : 2 * edgeSum G (restrictTo (G.neighborSet i) y) ≤ c ^ 2 / 2 := by
    have hM := weighted_mantel_on_set G (G.neighborSet i) y hy
      (neighborhood_triangle_free G hG)
    have hm' : mass (restrictTo (G.neighborSet i) y) ≤ c :=
      (Finset.sum_le_sum fun j _ => restrict_le hy (G.neighborSet i) j).trans_eq hm
    have hm0 : 0 ≤ mass (restrictTo (G.neighborSet i) y) := scalarMass_nonneg (restrictTo_nonneg hy)
    linarith only [hM, pow_le_pow_left₀ hm0 hm' 2]
  rw [triples_const, triples_vertex_sum, triples_first] at hcount
  rw [mul_comm (1 - 3 * c)]
  refine hcount.trans ?_
  rw [← hqsum, mul_assoc (3 : ℝ), mul_comm (c ^ 2 / 2), Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hlink i) (hweight i)) (by norm_num)

private lemma triangle_bound {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {w x y : Fin n → ℝ} {X : Set (Fin n)} {z δ : ℝ}
    (hw : 0 ≤ w) (hsum : mass w = 1) (h : First G w X x y z δ)
    (hc : mass y ≤ 1 / 3) : (1 - 3 * mass y) * (4 * z - 1) ≤ 3 * δ := by
  have lo := triangle_lower G h.hy h.pos rfl h.outside
  have hi := triangle_upper hG hw hsum h.hy rfl h.total h.maxDeg h.deficit
  apply Algebra.triangle_linear (tau := pairs G y (common G y) / 6) h.pos
    (by linarith only [hc])
  · linarith only [lo]
  · linarith only [hi]

/-! ## The score maximum and the two ellipses -/

/-- A neighbor's contribution is its mass times its degree in the first part. -/
private def score (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  deg G (fun j => x j * deg G x j)

private lemma score_eq (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    score G x i = mix G (restrictTo (G.neighborSet i) x) x := by
  unfold score mix
  rw [weightedDegree]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j <;> simp [restrictTo, hij]

private lemma score_sum (G : SimpleGraph (Fin n)) (x u : Fin n → ℝ) :
    (∑ i, u i * score G x i) = ∑ i, x i * deg G x i * deg G u i :=
  mix_symm G u (fun i => x i * deg G x i)

private lemma max_score (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} {X : Set (Fin n)}
    (hx : 0 ≤ x) (hX : Function.support x ⊆ X) (hm : 0 < mass x) (he : 0 < edgeSum G x) :
    ∃ u ∈ X, 0 < score G x u ∧ ∀ i ∈ X, score G x i ≤ score G x u := by
  let A := Finset.univ.filter fun i => i ∈ X
  have hA (i : Fin n) : i ∈ A ↔ i ∈ X := by simp [A]
  have hn : A.Nonempty := by
    by_contra h
    have hz : mass x = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hi
      exact h ⟨i, (hA i).mpr (hX hi)⟩
    exact hm.ne' hz
  obtain ⟨u, hu, hmax⟩ := A.exists_max_image (score G x) hn
  have hub (i : Fin n) (hi : i ∈ X) := hmax i ((hA i).mpr hi)
  refine ⟨u, (hA u).mp hu, ?_, hub⟩
  have hb := sum_bound (f := score G x) hx (fun i hi => hub i (hX hi))
  rw [score_sum] at hb
  simp only [mul_assoc, ← sq] at hb
  have hcs := moment_bound hx hm (deg G x)
  change mix G x x ^ 2 ≤ _ at hcs
  rw [mix_self] at hcs
  have h₂ : 0 < ∑ i, x i * deg G x i ^ 2 :=
    pos_of_mul_pos_right ((sq_pos_of_pos (mul_pos (by norm_num) he)).trans_le hcs) hm.le
  exact pos_of_mul_pos_right (h₂.trans_le hb) hm.le

private lemma indep_degree (G : SimpleGraph (Fin n)) {p : Fin n → ℝ}
    (hi : G.CliqueFreeOn (Function.support p) 2) (i : Fin n) (hi' : p i ≠ 0) :
    deg G p i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : p j = 0
  · simp [hj]
  have hne : ¬ G.Adj i j := fun hij => G.cliqueFreeOn_two.mp hi hi' hj hij.ne hij
  simp [hne]

private lemma indep_cost (G : SimpleGraph (Fin n)) {p : Fin n → ℝ}
    (hi : G.CliqueFreeOn (Function.support p) 2) : edgeSum G p = 0 := by
  have h : mix G p p = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    rw [indep_degree G hi i hpi, mul_zero]
  rw [mix_self] at h
  linarith only [h]

private def mixedMoment (G : SimpleGraph (Fin n)) (p r : Fin n → ℝ) (K : ℝ) : ℝ :=
  ∑ i, r i * ((deg G p i + deg G r i) * (deg G p i + K * deg G r i))

/-- Multiply the score inequality by the weights on P and by K times the
weights on R. Here K = 1/θ, so both applications use integral coefficients. -/
private lemma score_bound (G : SimpleGraph (Fin n)) {p r : Fin n → ℝ} {t : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hi : G.CliqueFreeOn (Function.support p) 2)
    (hmax : ∀ i, (p + r) i ≠ 0 → score G (p + r) i ≤ t) {K : ℝ} (hk : 0 ≤ K) :
    K * (∑ i, p i * deg G r i ^ 2) + mixedMoment G p r K ≤ (mass p + K * mass r) * t := by
  have hp' := sum_bound (f := score G (p + r)) hp (fun i hpi =>
    hmax i (ne_of_gt (add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (show 0 ≤ p i from hp i) (Ne.symm hpi)) (hr i))))
  have hr' := sum_bound (f := score G (p + r)) hr (fun i hri =>
    hmax i (ne_of_gt (add_pos_of_nonneg_of_pos (hp i)
      (lt_of_le_of_ne (show 0 ≤ r i from hr i) (Ne.symm hri)))))
  calc
    _ = (∑ i, p i * score G (p + r) i) + K * (∑ i, r i * score G (p + r) i) := by
      rw [score_sum, score_sum]
      unfold mixedMoment
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.add_apply, deg_add]
      by_cases hpi : p i = 0
      · rw [hpi]
        ring
      · rw [indep_degree G hi i hpi]
        ring
    _ ≤ mass p * t + K * (mass r * t) := add_le_add hp' (mul_le_mul_of_nonneg_left hr' hk)
    _ = _ := by ring

/-- Expanding the square leaves exactly the second moment of the degrees
inside R. Its coefficient vanishes at K = 1. -/
private lemma mixed_moment_bound (G : SimpleGraph (Fin n)) (p : Fin n → ℝ)
    {r : Fin n → ℝ} (hr : 0 ≤ r) (hR : 0 < mass r)
    (hf : G.CliqueFreeOn (Function.support r) 3) (K : ℝ) :
    (2 * mix G p r + (K + 1) * (2 * edgeSum G r)) ^ 2 ≤
      mass r * (4 * mixedMoment G p r K + (K - 1) ^ 2 * (mass r * edgeSum G r)) := by
  let f := fun i => 2 * deg G p i + (K + 1) * deg G r i
  have hf₁ : (∑ i, r i * f i) = 2 * mix G p r + (K + 1) * (2 * edgeSum G r) := by
    rw [mix_symm G p, ← mix_self]
    unfold mix f
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hf₂ : (∑ i, r i * f i ^ 2) =
      4 * mixedMoment G p r K + (K - 1) ^ 2 * (∑ i, r i * deg G r i ^ 2) := by
    unfold mixedMoment f
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcs := moment_bound hr hR f
  rw [hf₁, hf₂] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (triangle_free_moment G hr hf) (sq_nonneg _)) _) hR.le)

/-- The two weighted variances are nonnegative by `moment_bound`. Multiplying
by 4PR clears both means before the final substitutions t = PRh and s = R²g. -/
private lemma score_quadratic (G : SimpleGraph (Fin n)) {p r : Fin n → ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hP : 0 < mass p) (hR : 0 < mass r)
    (hi : G.CliqueFreeOn (Function.support p) 2) (hf : G.CliqueFreeOn (Function.support r) 3)
    (hmax : ∀ i, (p + r) i ≠ 0 → score G (p + r) i ≤ mix G p r) {K : ℝ} (hk : 0 ≤ K) :
    4 * K * mass r * mix G p r ^ 2 +
        mass p * (2 * mix G p r + (K + 1) * (2 * edgeSum G r)) ^ 2 -
        mass p * (K - 1) ^ 2 * mass r ^ 2 * edgeSum G r ≤
      4 * mass p * mass r * (mass p + K * mass r) * mix G p r := by
  have h₁ := moment_bound hp hP (deg G r)
  change mix G p r ^ 2 ≤ _ at h₁
  have h₂ := mixed_moment_bound G p hr hR hf K
  have h₃ := score_bound G hp hr hi hmax hk
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * K * mass r by positivity),
    mul_le_mul_of_nonneg_left h₂ hP.le,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4 * mass p * mass r by positivity)]

private lemma ellipses (G : SimpleGraph (Fin n)) {p r : Fin n → ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hP : 0 < mass p) (hR : 0 < mass r)
    (hi : G.CliqueFreeOn (Function.support p) 2) (hf : G.CliqueFreeOn (Function.support r) 3)
    (hmax : ∀ i, (p + r) i ≠ 0 → score G (p + r) i ≤ mix G p r)
    {g h : ℝ} (hs : edgeSum G r = mass r ^ 2 * g) (ht : mix G p r = mass p * mass r * h) :
    ellipseQ1 (mass p) (mass r) g (1 - h) ≤ 0 ∧
    ellipseQHalf (mass p) (mass r) g (1 - h) ≤ 0 := by
  have hscale : 0 < mass p * mass r ^ 2 := by positivity
  constructor
  · have hb := score_quadratic G hp hr hP hR hi hf hmax (K := 1) (by norm_num)
    rw [hs, ht] at hb
    have eq := Algebra.theta_one (mass p) (mass r) g h
    apply le_of_mul_le_mul_left _ hscale
    rw [mul_zero]
    change mass p * mass r ^ 2 * Algebra.ellipse (4 * mass r ^ 2) (2 * mass p * mass r)
      (mass p * (mass p + mass r)) (4 * mass p * mass r) g (1 - h) ≤ 0
    rw [eq]
    linarith only [hb]
  · have hb := score_quadratic G hp hr hP hR hi hf hmax (K := 2) (by norm_num)
    rw [hs, ht] at hb
    have eq := Algebra.theta_half (mass p) (mass r) g h
    apply le_of_mul_le_mul_left _ hscale
    rw [mul_zero]
    change mass p * mass r ^ 2 * Algebra.ellipse (36 * mass r ^ 2) (12 * mass p * mass r)
      (4 * mass p ^ 2 + 8 * mass p * mass r) (24 * mass p * mass r - mass r ^ 2) g (1 - h) ≤ 0
    rw [eq]
    linarith only [hb]

private structure Second (G : SimpleGraph (Fin n)) (x p r : Fin n → ℝ) (g h : ℝ) : Prop where
  hp : 0 ≤ p
  hr : 0 ≤ r
  split : x = p + r
  hP : 0 < mass p
  hR : 0 < mass r
  independent : edgeSum G p = 0
  internal : edgeSum G r = mass r ^ 2 * g
  between : mix G p r = mass p * mass r * h
  gBox : 0 ≤ g ∧ g ≤ 1 / 4
  hBox : 0 ≤ h ∧ h ≤ 1
  one : ellipseQ1 (mass p) (mass r) g (1 - h) ≤ 0
  half : ellipseQHalf (mass p) (mass r) g (1 - h) ≤ 0

private lemma second_split (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} {X : Set (Fin n)}
    (hx : 0 ≤ x) (hX : Function.support x ⊆ X) (hf : G.CliqueFreeOn X 3)
    (hm : 0 < mass x) (he : 0 < edgeSum G x) : ∃ p r g h, Second G x p r g h := by
  obtain ⟨u, hu, ht, hub⟩ := max_score G hx hX hm he
  let p := restrictTo (G.neighborSet u) x
  let r := restrictTo (G.neighborSet u)ᶜ x
  have hp : 0 ≤ p := restrictTo_nonneg hx
  have hr : 0 ≤ r := restrictTo_nonneg hx
  have hpr : x = p + r := (restrictTo_complement_add (G.neighborSet u) x).symm
  have hsub {z : Fin n → ℝ} (hz : 0 ≤ z) (hle : z ≤ x) : Function.support z ⊆ X := by
    intro i hi
    exact hX ((lt_of_le_of_ne (show 0 ≤ z i from hz i) (Ne.symm hi)).trans_le (hle i)).ne'
  have hi : G.CliqueFreeOn (Function.support p) 2 := by
    refine SimpleGraph.CliqueFreeOn.subset G ?_ (hf.of_succ G hu)
    exact fun i hi' => ⟨hsub hp (restrict_le hx _) hi', support_restrictTo_subset _ x hi'⟩
  have hf' := SimpleGraph.CliqueFreeOn.subset G (hsub hr (restrict_le hx _)) hf
  have hep := indep_cost G hi
  have hscore : score G x u = mix G p r := by
    rw [score_eq]
    change mix G p x = mix G p r
    conv_lhs => rhs; rw [hpr]
    rw [mix_add_right, mix_self, hep, mul_zero, zero_add]
  rw [hscore] at ht
  have hmax (i : Fin n) (hi' : (p + r) i ≠ 0) : score G (p + r) i ≤ mix G p r := by
    rw [← hpr] at hi' ⊢
    exact (hub i (hX hi')).trans_eq hscore
  have hcap := (mix_bounds G hp hr).2
  have hprod := ht.trans_le hcap
  have hP := pos_of_mul_pos_left hprod (scalarMass_nonneg hr)
  have hR := pos_of_mul_pos_right hprod hP.le
  let g := edgeSum G r / mass r ^ 2
  let h := mix G p r / (mass p * mass r)
  have hg0 : 0 ≤ g := div_nonneg (edgeSum_nonneg G hr) (sq_nonneg _)
  have hg1 : g ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by
    linarith only [mantel G hr (Set.Subset.refl _) hf'])
  have hh0 : 0 ≤ h := (div_pos ht hprod).le
  have hh1 : h ≤ 1 := (div_le_one hprod).mpr hcap
  have hs : edgeSum G r = mass r ^ 2 * g := (mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne')).symm
  have ht' : mix G p r = mass p * mass r * h := (mul_div_cancel₀ _ hprod.ne').symm
  obtain ⟨h₁, h₂⟩ := ellipses G hp hr hP hR hi hf' hmax hs ht'
  exact ⟨p, r, g, h, hp, hr, hpr, hP, hR, hep, hs, ht', ⟨hg0, hg1⟩, ⟨hh0, hh1⟩, h₁, h₂⟩

/-! ## Ordering the two parts and choosing the cut -/

private def portion (x : Fin n → ℝ) (m : ℝ) : Fin n → ℝ := (m / mass x) • x

private lemma portion_nonneg {x : Fin n → ℝ} (hx : 0 ≤ x) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ portion x m :=
  fun i => mul_nonneg (div_nonneg hm (scalarMass_nonneg hx)) (hx i)

private lemma portion_mass {x : Fin n → ℝ} (hx : 0 < mass x) (m : ℝ) :
    mass (portion x m) = m := (mass_scale _ _).trans (div_mul_cancel₀ _ hx.ne')

private lemma portion_zero (x : Fin n → ℝ) : portion x 0 = 0 := by
  funext i
  simp [portion]

private lemma portion_full {x : Fin n → ℝ} (hx : 0 < mass x) : portion x (mass x) = x := by
  simp [portion, div_self hx.ne']

private lemma portion_join {x : Fin n → ℝ} (hx : 0 < mass x) (m : ℝ) :
    portion x m + portion x (mass x - m) = x := by
  funext i
  simp only [portion, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← add_mul, ← add_div, add_sub_cancel, div_self hx.ne', one_mul]

private def left (s y : Fin n → ℝ) (q : ℝ) : Fin n → ℝ :=
  portion s (1 / 2 - q) + portion y q

private def right (s t y : Fin n → ℝ) (q : ℝ) : Fin n → ℝ :=
  portion s (mass s - (1 / 2 - q)) + t + portion y (mass y - q)

private structure Sides (G : SimpleGraph (Fin n)) (w s t y : Fin n → ℝ) : Prop where
  hs : 0 ≤ s
  ht : 0 ≤ t
  hy : 0 ≤ y
  ha : 0 < mass s
  hb : 0 < mass t
  hc : 0 < mass y
  small : mass y < 1 / 2
  total : mass s + mass t + mass y = 1
  split : w = s + t + y
  free : G.CliqueFreeOn (Function.support (s + t)) 3
  fail : Fails G w

private structure Start (G : SimpleGraph (Fin n)) (s t y : Fin n → ℝ)
    (large : Bool) (y₀ : ℝ) : Prop where
  eq : y₀ = if large then 0 else 1 / 2 - mass s
  big : large = true → 1 / 2 ≤ mass s
  small : large = false → mass s < 1 / 2 ∧ mass t < 1 / 2
  cost : C_cert < edgeSum G (right s t y y₀)

section Cuts
variable {G : SimpleGraph (Fin n)} {w s t y : Fin n → ℝ}

private lemma Sides.swap (h : Sides G w s t y) : Sides G w t s y :=
  ⟨h.ht, h.hs, h.hy, h.hb, h.ha, h.hc, h.small, by rw [add_comm (mass t)]; exact h.total,
    by rw [add_comm t]; exact h.split, by rw [add_comm t]; exact h.free, h.fail⟩

private lemma Sides.sum_cut (h : Sides G w s t y) (q : ℝ) :
    left s y q + right s t y q = w := by
  unfold left right
  calc
    _ = (portion s (1 / 2 - q) + portion s (mass s - (1 / 2 - q))) + t +
        (portion y q + portion y (mass y - q)) := by ac_rfl
    _ = _ := by rw [portion_join h.ha, portion_join h.hc, ← h.split]

private lemma Sides.valid (h : Sides G w s t y) {q : ℝ} (hq : 0 ≤ q)
    (hqa : 1 / 2 - q ≤ mass s) (hqc : q ≤ mass y) :
    0 ≤ left s y q ∧ 0 ≤ right s t y q ∧ mass (left s y q) = 1 / 2 ∧
    mass (right s t y q) = 1 / 2 ∧
    C_cert < max (edgeSum G (left s y q)) (edgeSum G (right s t y q)) := by
  have hl : 0 ≤ left s y q :=
    fun i => add_nonneg (portion_nonneg h.hs (sub_nonneg.mpr (hqc.trans h.small.le)) i)
      (portion_nonneg h.hy hq i)
  have hr : 0 ≤ right s t y q :=
    fun i => add_nonneg (add_nonneg (portion_nonneg h.hs (sub_nonneg.mpr hqa) i) (h.ht i))
      (portion_nonneg h.hy (sub_nonneg.mpr hqc) i)
  have ml : mass (left s y q) = 1 / 2 := by
    rw [left, mass_add, portion_mass h.ha, portion_mass h.hc, sub_add_cancel]
  have mr : mass (right s t y q) = 1 / 2 := by
    rw [right, mass_add, mass_add, portion_mass h.ha, portion_mass h.hc]
    linarith only [h.total]
  refine ⟨hl, hr, ml, mr, ?_⟩
  have he := h.sum_cut q
  have hbox (i : Fin n) : 0 ≤ left s y q i ∧ left s y q i ≤ w i :=
    ⟨hl i, (le_add_of_nonneg_right (hr i)).trans_eq (congrFun he i)⟩
  have hf := h.fail _ hbox (show 2 * mass (left s y q) = 1 by rw [ml]; norm_num)
  have eq : (fun i => w i - left s y q i) = right s t y q := by
    funext i
    rw [← congrFun he i, Pi.add_apply, add_sub_cancel_left]
  rwa [eq] at hf

private lemma Sides.mantel_half (h : Sides G w s t y) {u : Fin n → ℝ}
    (hu : 0 ≤ u) (hm : mass u = 1 / 2)
    (hsupp : ∀ i, s i = 0 → t i = 0 → u i = 0) : edgeSum G u ≤ 1 / 16 := by
  have hsub : Function.support u ⊆ Function.support (s + t) := by
    intro i hi he
    change s i + t i = 0 at he
    have hs0 : 0 ≤ s i := h.hs i
    have ht0 : 0 ≤ t i := h.ht i
    exact hi (hsupp i (by linarith only [he, hs0, ht0]) (by linarith only [he, hs0, ht0]))
  exact (mantel G hu hsub h.free).trans (by rw [hm]; norm_num)

private lemma Sides.top (h : Sides G w s t y) (ha : 1 / 2 - mass y ≤ mass s) :
    C_cert < edgeSum G (left s y (mass y)) ∧ edgeSum G (right s t y (mass y)) ≤ 1 / 16 := by
  obtain ⟨_, hr, _, mr, hf⟩ := h.valid h.hc.le ha le_rfl
  have hb := h.mantel_half hr mr (by
    intro i hsi hti
    simp [right, portion, hsi, hti])
  exact ⟨(lt_max_iff.mp hf).resolve_right (not_lt.mpr (hb.trans threshold.le)), hb⟩

private lemma Sides.large_start (h : Sides G w s t y) (ha : 1 / 2 ≤ mass s) :
    Start G s t y true 0 := by
  obtain ⟨hl, _, ml, _, hf⟩ := h.valid le_rfl (by rw [sub_zero]; exact ha) h.hc.le
  have hb := h.mantel_half hl ml (by
    intro i hsi _
    simp [left, portion, hsi])
  exact ⟨rfl, fun _ => ha, by simp, (lt_max_iff.mp hf).resolve_left
    (not_lt.mpr (hb.trans threshold.le))⟩

private lemma Sides.endpoint_swap (h : Sides G w s t y) :
    right s t y (1 / 2 - mass s) = left t y (1 / 2 - mass t) := by
  have he : mass y - (1 / 2 - mass s) = 1 / 2 - mass t := by linarith only [h.total]
  rw [right, left, sub_sub_cancel, sub_self, portion_zero, zero_add, sub_sub_cancel,
    portion_full h.hb, he]

private lemma Sides.choose_start (h : Sides G w s t y) :
    ∃ large y₀, Start G s t y large y₀ ∨ Start G t s y large y₀ := by
  rcases le_or_gt (1 / 2) (mass s) with ha | ha
  · exact ⟨true, 0, Or.inl (h.large_start ha)⟩
  rcases le_or_gt (1 / 2) (mass t) with hb | hb
  · exact ⟨true, 0, Or.inr (h.swap.large_start hb)⟩
  obtain ⟨_, _, _, _, hf⟩ := h.valid (sub_nonneg.mpr ha.le)
    (by rw [sub_sub_cancel]) (by linarith only [h.total, hb])
  rcases lt_max_iff.mp hf with hl | hr
  · exact ⟨false, 1 / 2 - mass t, Or.inr ⟨rfl, by simp, fun _ => ⟨hb, ha⟩,
      by rw [h.swap.endpoint_swap]; exact hl⟩⟩
  · exact ⟨false, 1 / 2 - mass s, Or.inl ⟨rfl, by simp, fun _ => ⟨ha, hb⟩, hr⟩⟩

private lemma Start.bounds {large : Bool} {y₀ : ℝ} (a : Start G s t y large y₀)
    (h : Sides G w s t y) :
    0 ≤ y₀ ∧ y₀ < mass y ∧ 1 / 2 - y₀ ≤ mass s := by
  rw [a.eq]
  cases large with
  | true =>
    exact ⟨le_rfl, h.hc, by simpa using a.big rfl⟩
  | false =>
    obtain ⟨ha, hb⟩ := a.small rfl
    exact ⟨sub_nonneg.mpr ha.le, by simpa only [Bool.false_eq_true, ite_false] using
      (show 1 / 2 - mass s < mass y by linarith only [h.total, hb]),
      by simp⟩

/-- Polarization cancels the quadratic term in the difference of the two costs. -/
private lemma Sides.affine (h : Sides G w s t y) (q₀ q₁ u : ℝ) :
    let D := fun q => edgeSum G (left s y q) - edgeSum G (right s t y q)
    D ((1 - u) * q₀ + u * q₁) = (1 - u) * D q₀ + u * D q₁ := by
  have hd (q : ℝ) : edgeSum G (left s y q) - edgeSum G (right s t y q) =
      (1 / 2 - q) / mass s * mix G s w + q / mass y * mix G y w - edgeSum G w := by
    calc
      _ = mix G (left s y q) w - edgeSum G w := by
        rw [← h.sum_cut q, mix_add_right, mix_self, cost_add]
        ring
      _ = _ := by rw [left, portion, portion, mix_add, mix_scale, mix_scale]
  dsimp only
  rw [hd, hd, hd]
  simp only [div_eq_mul_inv]
  ring

private lemma right_scale_lower (s t y : Fin n → ℝ) (q₀ q₁ u : ℝ)
    (h₀ : 0 ≤ right s t y q₀) (h₁ : 0 ≤ right s t y q₁) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1 - u) ^ 2 * edgeSum G (right s t y q₀) ≤
    edgeSum G (right s t y ((1 - u) * q₀ + u * q₁)) := by
  have he : right s t y ((1 - u) * q₀ + u * q₁) =
      (1 - u) • right s t y q₀ + u • right s t y q₁ := by
    funext i
    simp only [right, portion, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hL : 0 ≤ (1 - u) • right s t y q₀ := fun i => mul_nonneg (sub_nonneg.mpr hu') (h₀ i)
  have hR : 0 ≤ u • right s t y q₁ := fun i => mul_nonneg hu (h₁ i)
  rw [he, cost_add, cost_scale]
  exact le_trans (le_add_of_nonneg_right (edgeSum_nonneg G hR))
    (le_add_of_nonneg_right (mix_bounds G hL hR).1)

/-- If A starts below B, interpolate to equality. Otherwise move a controlled
distance from the starting point, retaining a strict lower bound on B. -/
private lemma interior_point {A B : ℝ → ℝ} {q₀ c : ℝ}
    (hc : q₀ < c) (hb : C_cert < B q₀) (ha : C_cert < A c) (hb' : B c ≤ 1 / 16)
    (hf : ∀ q, q₀ ≤ q → q ≤ c → C_cert < max (A q) (B q))
    (hd : ∀ u : ℝ, A ((1 - u) * q₀ + u * c) - B ((1 - u) * q₀ + u * c) =
      (1 - u) * (A q₀ - B q₀) + u * (A c - B c))
    (hsc : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (1 - u) ^ 2 * B q₀ ≤ B ((1 - u) * q₀ + u * c)) :
    ∃ q, q₀ < q ∧ q < c ∧ C_cert < A q ∧ C_cert < B q := by
  have hd₁ : 0 < A c - B c := by linarith only [ha, hb', threshold]
  have inside (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
      q₀ < (1 - u) * q₀ + u * c ∧ (1 - u) * q₀ + u * c < c := by
    constructor
    · linarith only [mul_pos hu (sub_pos.mpr hc)]
    · linarith only [mul_pos (sub_pos.mpr hu') (sub_pos.mpr hc)]
  rcases lt_or_ge (A q₀) (B q₀) with hlt | hge
  · let d := B q₀ - A q₀
    let D := d + (A c - B c)
    let u := d / D
    have hd₀ : 0 < d := sub_pos.mpr hlt
    have hD : 0 < D := add_pos hd₀ hd₁
    have hu : 0 < u := div_pos hd₀ hD
    have hu' : u < 1 := (div_lt_one hD).mpr (lt_add_of_pos_right _ hd₁)
    obtain ⟨hl, hr⟩ := inside u hu hu'
    have he : A ((1 - u) * q₀ + u * c) = B ((1 - u) * q₀ + u * c) := by
      have hmul : u * D = d := div_mul_cancel₀ _ hD.ne'
      unfold D d at hmul
      linarith only [hd u, hmul]
    have hg := hf _ hl.le hr.le
    rw [he, max_self] at hg
    exact ⟨_, hl, hr, hg.trans_eq he.symm, hg⟩
  · have hb₀ : 0 < B q₀ := (show (0 : ℝ) < 1 / 16 by norm_num).trans (threshold.trans hb)
    let u := (B q₀ - C_cert) / (4 * B q₀)
    have hD : 0 < 4 * B q₀ := by positivity
    have hu : 0 < u := div_pos (sub_pos.mpr hb) hD
    have hu' : u < 1 := (div_lt_one hD).mpr (by linarith only [hb₀, threshold])
    obtain ⟨hl, hr⟩ := inside u hu hu'
    have hmul : u * (4 * B q₀) = B q₀ - C_cert := div_mul_cancel₀ _ hD.ne'
    have hB : C_cert < B ((1 - u) * q₀ + u * c) := by
      refine lt_of_lt_of_le ?_ (hsc u hu.le hu'.le)
      linarith only [hmul, hb, mul_nonneg (sq_nonneg u) hb₀.le]
    refine ⟨_, hl, hr, ?_, hB⟩
    linarith only [hd u, hB, mul_pos hu hd₁,
      mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hge)]

private lemma Sides.interior (b : Sides G w s t y) {large : Bool} {y₀ : ℝ}
    (a : Start G s t y large y₀) :
    ∃ q, y₀ < q ∧ q < mass y ∧ C_cert < edgeSum G (left s y q) ∧
      C_cert < edgeSum G (right s t y q) := by
  obtain ⟨h₀, hc, ha⟩ := a.bounds b
  have hcap : 1 / 2 - mass y ≤ mass s := by linarith only [hc, ha]
  obtain ⟨hl, hr⟩ := b.top hcap
  apply interior_point (A := fun q => edgeSum G (left s y q))
    (B := fun q => edgeSum G (right s t y q)) hc a.cost hl hr
  · intro q hq hq'
    exact (b.valid (h₀.trans hq) (by linarith only [hq, ha]) hq').2.2.2.2
  · exact b.affine y₀ (mass y)
  · intro u hu hu'
    exact right_scale_lower s t y y₀ (mass y) u (b.valid h₀ ha hc.le).2.1
      (b.valid b.hc.le hcap le_rfl).2.1 hu hu'

end Cuts

/-! ## Missing cross-edge densities and exact cut costs -/

/-- In either order the nonindependent part carries the entire internal
edge mass. The two ellipse arguments always retain the order P, R. -/
private structure Shape (G : SimpleGraph (Fin n)) (s t : Fin n → ℝ)
    (ind : Bool) (g h : ℝ) : Prop where
  first : edgeSum G s = mass s ^ 2 * (if ind then 0 else g)
  second : edgeSum G t = mass t ^ 2 * (if ind then g else 0)
  between : mix G s t = mass s * mass t * h
  one : ellipseQ1 (if ind then mass s else mass t) (if ind then mass t else mass s)
    g (1 - h) ≤ 0
  half : ellipseQHalf (if ind then mass s else mass t) (if ind then mass t else mass s)
    g (1 - h) ≤ 0

private structure Densities (G : SimpleGraph (Fin n)) (s t y : Fin n → ℝ)
    (α β z δ : ℝ) : Prop where
  boxS : 0 ≤ α ∧ α ≤ 1
  boxT : 0 ≤ β ∧ β ≤ 1
  fromS : mix G s y = mass s * mass y * (1 - α)
  fromT : mix G t y = mass t * mass y * (1 - β)
  outside : edgeSum G y = mass y ^ 2 * z
  average : mass s * α + mass t * β = 2 * mass y * z + δ

section Prices
variable {G : SimpleGraph (Fin n)} {w s t y : Fin n → ℝ} {X : Set (Fin n)}
  {ind : Bool} {g h z δ α β : ℝ}

private lemma missing (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (ha : 0 < mass x) (hc : 0 < mass y) :
    ∃ α : ℝ, (0 ≤ α ∧ α ≤ 1) ∧ mix G x y = mass x * mass y * (1 - α) := by
  have hpos := mul_pos ha hc
  obtain ⟨hlo, hhi⟩ := mix_bounds G hx hy
  refine ⟨1 - mix G x y / (mass x * mass y),
    ⟨sub_nonneg.mpr ((div_le_one hpos).mpr hhi), sub_le_self _ (div_nonneg hlo hpos.le)⟩, ?_⟩
  rw [sub_sub_cancel, mul_div_cancel₀ _ hpos.ne']

private lemma densities (f : First G w X (s + t) y z δ) (b : Sides G w s t y) :
    ∃ α β, Densities G s t y α β z δ := by
  obtain ⟨α, hα, hs⟩ := missing G b.hs b.hy b.ha b.hc
  obtain ⟨β, hβ, ht⟩ := missing G b.ht b.hy b.hb b.hc
  have hd := f.deficit
  rw [f.split, mass_add, mix_add_right, mix_self, mix_symm G y (s + t),
    mix_add, hs, ht, f.outside] at hd
  refine ⟨α, β, hα, hβ, hs, ht, f.outside, ?_⟩
  apply mul_left_cancel₀ b.hc.ne'
  linarith only [hd]

private lemma cost_portion {x : Fin n → ℝ} {v : ℝ} (ha : 0 < mass x)
    (he : edgeSum G x = mass x ^ 2 * v) (m : ℝ) :
    edgeSum G (portion x m) = m ^ 2 * v := by
  rw [portion, cost_scale, he, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ ha.ne']

private lemma mix_portions {x y : Fin n → ℝ} {v : ℝ} (ha : 0 < mass x)
    (hb : 0 < mass y) (he : mix G x y = mass x * mass y * v) (m l : ℝ) :
    mix G (portion x m) (portion y l) = m * l * v := by
  rw [portion, portion, mix_scale, mix_scale_right, he]
  calc
    _ = (m / mass x * mass x) * (l / mass y * mass y) * v := by ring
    _ = _ := by rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']

private lemma profile_cost (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) (m l q : ℝ) :
    edgeSum G (portion s m + portion t l + portion y q) =
      chi ind m l * g + m * l * h + (m * (1 - α) + l * (1 - β)) * q + q ^ 2 * z := by
  rw [cost_add, cost_add, mix_add, cost_portion b.ha o.first, cost_portion b.hb o.second,
    cost_portion b.hc ρ.outside, mix_portions b.ha b.hb o.between, mix_portions b.ha b.hc ρ.fromS,
    mix_portions b.hb b.hc ρ.fromT]
  cases ind <;> simp only [chi, ite_true, Bool.false_eq_true, ite_false] <;> ring

private lemma density_cost (f : First G w X (s + t) y z δ) (o : Shape G s t ind g h) :
    rowJ C_cert (mass s) (mass t) (mass y) (mass (s + t)) (if ind then mass t else mass s)
      g h z = edgeSum G w - 4 * C_cert + mass y * δ := by
  rw [rowJ, f.cost, cost_add, o.first, o.second, o.between]
  cases ind <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

private lemma left_cost (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) (q : ℝ) :
    rowL ind C_cert q g z = edgeSum G (left s y q) - C_cert + (1 / 2 - q) * q * α := by
  have he := profile_cost b o ρ (1 / 2 - q) 0 q
  rw [portion_zero, add_zero] at he
  rw [left, he, rowL]
  ring

private lemma right_cost (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) (q : ℝ) :
    rowU ind C_cert (mass s) (mass t) (mass y) q g h z =
      edgeSum G (right s t y q) - C_cert - (1 / 2 - q) * (mass y - q) * α + (mass y - q) * δ := by
  have he := profile_cost b o ρ (mass s - (1 / 2 - q)) (mass t) (mass y - q)
  rw [portion_full b.hb] at he
  rw [right, he, rowU]
  have hd : δ = mass s * α + mass t * β - 2 * mass y * z := by linarith only [ρ.average]
  rw [hd]
  ring

private lemma other_cost (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) :
    let r := 1 / 2 - mass y
    rowV ind C_cert (mass t) (mass y) r g z =
      mass t * (edgeSum G (left t y (mass y)) - C_cert) - mass s * r * mass y * α + r * mass y * δ := by
  have he := profile_cost b o ρ 0 (1 / 2 - mass y) (mass y)
  rw [portion_zero, zero_add] at he
  dsimp only
  rw [left, he, rowV]
  have hd : δ = mass s * α + mass t * β - 2 * mass y * z := by linarith only [ρ.average]
  rw [hd]
  ring

end Prices

/-! ## Cancellation of the unknown cross density

Each strict lower bound keeps the full deficit. Thus the same ten
calculations apply both before and after using the triangle inequality.
-/

private structure RowBounds (ind large : Bool) (a b c d r y y₀ g h z δ α : ℝ) : Prop where
  ha : 0 < a
  hc : 0 < c
  hr : 0 < r
  hy₀ : 0 ≤ y₀
  hlo : y₀ < y
  hhi : y < c
  hsmall : c < 1 / 2
  box : 0 ≤ α ∧ α ≤ 1
  J : c * δ < rowJ C_cert a b c d (if ind then b else a) g h z
  L : (1 / 2 - y) * y * α < rowL ind C_cert y g z
  Lc : r * c * α < rowL ind C_cert c g z
  U : -((1 / 2 - y) * (c - y) * α) + (c - y) * δ < rowU ind C_cert a b c y g h z
  U₀ : -((1 / 2 - y₀) * (c - y₀) * α) + (c - y₀) * δ < rowU ind C_cert a b c y₀ g h z
  V : large = false → -(a * r * c * α) + r * c * δ < rowV ind C_cert b c r g z

private lemma cancel_pair {l t α k δ L U : ℝ} (hl : 0 < l) (ht : 0 < t)
    (hL : l * α < L) (hU : -(t * α) + k * δ < U) :
    l * k * δ < t * L + l * U := by
  linarith only [mul_lt_mul_of_pos_left hL ht, mul_lt_mul_of_pos_left hU hl]

private lemma RowBounds.base {ind large : Bool} {a b c d r y y₀ g h z δ α : ℝ}
    (H : RowBounds ind large a b c d r y y₀ g h z δ α)
    (j : ℕ) (hj : j < 10) (hv : large = true → j ≠ 7 ∧ j ≠ 8) :
    0 ≤ rowKappa c r y y₀ j ∧
    rowKappa c r y y₀ j * δ < baseRowVal ind C_cert a b c d r y y₀ g h z j := by
  have hy := H.hy₀.trans_lt H.hlo
  have he := sub_pos.mpr H.hhi
  have he₀ := sub_pos.mpr (H.hlo.trans H.hhi)
  have hm := sub_pos.mpr (H.hhi.trans H.hsmall)
  have hm₀ := sub_pos.mpr (H.hlo.trans (H.hhi.trans H.hsmall))
  have hl := mul_pos hm hy
  have hrc := mul_pos H.hr H.hc
  have ht := mul_pos hm he
  have ht₀ := mul_pos hm₀ he₀
  have harc := mul_pos (mul_pos H.ha H.hr) H.hc
  have cases_j : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases cases_j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨H.hc.le, H.J⟩
  · refine ⟨le_rfl, ?_⟩
    change 0 * δ < rowL ind C_cert y g z
    rw [zero_mul]
    exact (mul_nonneg hl.le H.box.1).trans_lt H.L
  · refine ⟨le_rfl, ?_⟩
    change 0 * δ < rowL ind C_cert c g z
    rw [zero_mul]
    exact (mul_nonneg hrc.le H.box.1).trans_lt H.Lc
  · refine ⟨(mul_pos he hy).le, ?_⟩
    change (c - y) * y * δ < (c - y) * rowL ind C_cert y g z +
      y * rowU ind C_cert a b c y g h z
    linarith only [mul_lt_mul_of_pos_left H.L he, mul_lt_mul_of_pos_left H.U hy]
  · exact ⟨(mul_pos hl he₀).le, cancel_pair hl ht₀ H.L H.U₀⟩
  · exact ⟨(mul_pos hrc he).le, cancel_pair hrc ht H.Lc H.U⟩
  · exact ⟨(mul_pos hrc he₀).le, cancel_pair hrc ht₀ H.Lc H.U₀⟩
  · have hv' : large = false := Bool.eq_false_iff.mpr fun h' => (hv h').1 rfl
    exact ⟨(mul_pos hl hrc).le, cancel_pair hl harc H.L (H.V hv')⟩
  · have hv' : large = false := Bool.eq_false_iff.mpr fun h' => (hv h').2 rfl
    exact ⟨(mul_pos hrc hrc).le, cancel_pair hrc harc H.Lc (H.V hv')⟩
  · refine ⟨he₀.le, ?_⟩
    change (c - y₀) * δ < rowU ind C_cert a b c y₀ g h z + (1 / 2 - y₀) * (c - y₀)
    linarith only [H.U₀, mul_le_of_le_one_right ht₀.le H.box.2]

/-- Slots 11 and 12 follow too, since their deficit multipliers are zero. -/
private lemma RowBounds.all {ind large : Bool} {a b c d r y y₀ g h z δ α : ℝ}
    (H : RowBounds ind large a b c d r y y₀ g h z δ α) (hδ : 0 ≤ δ)
    (htri : c ≤ 1 / 3 → (1 - 3 * c) * (4 * z - 1) ≤ 3 * δ)
    (j : ℕ) (hj : j < 20)
    (hv : large = true → j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 17 ∧ j ≠ 18)
    (ht : 10 ≤ j → c ≤ 1 / 3) : 0 < rowVal ind C_cert a b c d r y y₀ g h z j := by
  have hv' (hl : large = true) : j % 10 ≠ 7 ∧ j % 10 ≠ 8 := by
    obtain ⟨_, _, _, _⟩ := hv hl
    omega
  obtain ⟨hk, hb⟩ := H.base (j % 10) (Nat.mod_lt _ (by decide)) hv'
  unfold rowVal
  dsimp only
  split
  · exact (mul_nonneg hk hδ).trans_lt hb
  · rename_i h10
    have ht' := htri (ht (le_of_not_gt h10))
    linarith only [hb, mul_le_mul_of_nonneg_left ht' hk]

private lemma row_bounds {G : SimpleGraph (Fin n)} {w s t y : Fin n → ℝ}
    {X : Set (Fin n)} {ind large : Bool} {g h z δ α β q q₀ : ℝ}
    (f : First G w X (s + t) y z δ) (b : Sides G w s t y) (o : Shape G s t ind g h)
    (ρ : Densities G s t y α β z δ) (a : Start G s t y large q₀)
    (hp : 4 * C_cert < edgeSum G w) (hlo : q₀ < q) (hhi : q < mass y)
    (hl : C_cert < edgeSum G (left s y q)) (hr : C_cert < edgeSum G (right s t y q)) :
    RowBounds ind large (mass s) (mass t) (mass y) (mass (s + t)) (1 / 2 - mass y)
      q q₀ g h z δ α := by
  obtain ⟨h₀, hc, ha⟩ := a.bounds b
  have hh := (b.top (by linarith only [ha, hc])).1
  refine ⟨b.ha, b.hc, sub_pos.mpr b.small, h₀, hlo, hhi, b.small, ρ.boxS,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [density_cost f o]
    linarith only [hp]
  · rw [left_cost b o ρ]
    linarith only [hl]
  · rw [left_cost b o ρ]
    linarith only [hh]
  · rw [right_cost b o ρ]
    linarith only [hr]
  · rw [right_cost b o ρ]
    linarith only [a.cost]
  · intro hs
    have ht : 1 / 2 - mass y ≤ mass t := by linarith only [b.total, (a.small hs).1]
    have hw := (b.swap.top ht).1
    have hv := other_cost b o ρ
    dsimp only at hv
    rw [hv]
    linarith only [mul_pos b.hb (sub_pos.mpr hw)]

/-! ## Packaging the state in either order -/

private lemma assemble {G : SimpleGraph (Fin n)} {w s t y : Fin n → ℝ} {X : Set (Fin n)}
    {ind large : Bool} {g h z δ q₀ : ℝ}
    (f : First G w X (s + t) y z δ) (b : Sides G w s t y) (o : Shape G s t ind g h)
    (a : Start G s t y large q₀) (hp : 4 * C_cert < edgeSum G w)
    (hg : 0 ≤ g ∧ g ≤ 1 / 4) (hh : 0 ≤ h ∧ h ≤ 1)
    (htri : mass y ≤ 1 / 3 → (1 - 3 * mass y) * (4 * z - 1) ≤ 3 * δ) :
    Nonempty ScalarState := by
  obtain ⟨α, β, ρ⟩ := densities f b
  obtain ⟨q, hlo, hhi, hl, hr⟩ := b.interior a
  have rows := row_bounds f b o ρ a hp hlo hhi hl hr
  exact ⟨{
    indep := ind
    large := large
    a := mass s
    b := mass t
    c := mass y
    d := mass (s + t)
    r := 1 / 2 - mass y
    y := q
    y0 := q₀
    e := mass y - q
    g := g
    h := h
    z := z
    delta := δ
    ha_pos := b.ha
    hb_pos := b.hb
    hc_pos := b.hc
    hr_pos := sub_pos.mpr b.small
    hsum_abc := b.total
    hd_eq := by linarith only [f.total]
    hr_eq := rfl
    he_eq := rfl
    hy0_eq := a.eq
    hregime_large := a.big
    hregime_small := a.small
    hy_gt_y0 := hlo
    hy_lt_c := hhi
    hg_nonneg := hg.1
    hg_le := hg.2
    hh_nonneg := hh.1
    hh_le := hh.2
    hz_nonneg := f.zBox.1
    hz_le := f.zBox.2
    hdelta_nonneg := f.nonneg
    hellipse1 := o.one
    hellipseHalf := o.half
    htriangle := htri
    hrows := fun j hj _ _ => rows.all f.nonneg htri j hj
  }⟩

end Reduction

open Reduction

/-- A K₄-free normalized weighting with no successful fractional bisection
yields a scalar state with the strict rows required for its regime. -/
theorem graph_to_scalar_state {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1)
    (hfail : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) →
      2 * (∑ i, x i) = 1 →
      max (Game7.Round3.edgeSum G x) (Game7.Round3.edgeSum G (fun i => w i - x i)) >
        Game7.FinalClosure.C_cert) :
    Nonempty Game7.FinalClosure.ScalarState := by
  have hp := dense (G := G) (w := w) hw hsum hfail
  obtain ⟨X, x, y, z, δ, f⟩ := first_split hG hw hsum hp
  have tri := triangle_bound hG hw hsum f
  have hm : 0 < scalarMass x := by linarith only [f.total, f.small]
  obtain ⟨p, r, g, h, e⟩ := second_split G f.hx f.support f.free hm f.inside
  rw [e.split] at f
  have b : Sides G w p r y :=
    ⟨e.hp, e.hr, f.hy, e.hP, e.hR, f.pos, f.small, by rw [← mass_add]; exact f.total,
      f.split, SimpleGraph.CliqueFreeOn.subset G f.support f.free, hfail⟩
  obtain ⟨large, q₀, a | a⟩ := b.choose_start
  · have o : Shape G p r true g h :=
      ⟨by simp [e.independent], e.internal, e.between, e.one, e.half⟩
    exact assemble f b o a hp e.gBox e.hBox tri
  · have o : Shape G r p false g h :=
      ⟨e.internal, by simp [e.independent],
        by rw [mix_symm, e.between, mul_comm (scalarMass p)], e.one, e.half⟩
    rw [add_comm p r] at f
    exact assemble f b.swap o a hp e.gBox e.hBox tri

end
end Game7.FinalClosure
