import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import SharedScalarState
import r5_lean_data
import r5_contact
import r5_algebra

/-!
# Soundness of the Game 7 tetrahedral certificate checker

The executable checks use integer coefficients throughout. For proofs, each
covered state supplies one family of barycentric weights. Polynomial evaluation
at those weights connects the sign tests to the scalar inequalities.

Ordinary leaves use the lower exterior threshold. Contact leaves use the
certified threshold itself and are restricted to the large regime.
-/

namespace Game7.Round5

open FinalClosure

/-! ## Sparse integer polynomials -/

/-- A four-variable monomial, stored by its four natural exponents. -/
structure Mono where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  deriving DecidableEq, Repr

abbrev Poly4 := List (Mono × Int)

namespace Mono

def add (a b : Mono) : Mono :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3⟩

def basis (i : Fin 4) : Mono :=
  ⟨if i.val = 0 then 1 else 0,
   if i.val = 1 then 1 else 0,
   if i.val = 2 then 1 else 0,
   if i.val = 3 then 1 else 0⟩

def eval (m : Mono) (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ m.e0 * x 1 ^ m.e1 * x 2 ^ m.e2 * x 3 ^ m.e3

/-- Lexicographic comparison. Adding a fixed exponent vector preserves this order. -/
def lt (a b : Mono) : Bool :=
  if a.e0 != b.e0 then a.e0 < b.e0
  else if a.e1 != b.e1 then a.e1 < b.e1
  else if a.e2 != b.e2 then a.e2 < b.e2
  else a.e3 < b.e3

end Mono

def termEval (t : Mono × Int) (x : Fin 4 → ℝ) : ℝ :=
  (t.2 : ℝ) * Mono.eval t.1 x

def evalPoly4 : Poly4 → (Fin 4 → ℝ) → ℝ
  | [], _ => 0
  | t :: p, x => termEval t x + evalPoly4 p x

/-- Emit a term only when it survives cancellation. -/
private def emitTerm (t : Mono × Int) (p : Poly4) : Poly4 :=
  if t.2 = 0 then p else t :: p

/-- Insert into a sorted list. The continuation processes the suffix only, so
adding two sorted polynomials traverses each input once. -/
private def insertWith (t : Mono × Int) (rest : Poly4 → Poly4) : Poly4 → Poly4
  | [] => emitTerm t (rest [])
  | b :: q =>
    if t.1.lt b.1 then emitTerm t (rest (b :: q))
    else if t.1 = b.1 then emitTerm (t.1, t.2 + b.2) (rest q)
    else b :: insertWith t rest q

def insertTerm (t : Mono × Int) (p : Poly4) : Poly4 :=
  insertWith t (fun q => q) p

def normalize (p : Poly4) : Poly4 := p.foldr insertTerm []

private def mergeTerms : Poly4 → Poly4 → Poly4
  | [] => fun q => q
  | t :: p => insertWith t (mergeTerms p)

def addNorm (p q : Poly4) : Poly4 := mergeTerms (normalize p) (normalize q)
def add := addNorm
def neg : Poly4 → Poly4
  | [] => []
  | (m, c) :: p => (m, -c) :: neg p
def subNorm (p q : Poly4) : Poly4 := addNorm p (neg q)
def sub := subNorm
def scaleInt (k : Int) : Poly4 → Poly4
  | [] => []
  | (m, c) :: p => emitTerm (m, k * c) (scaleInt k p)

private def timesTerm (a : Mono × Int) (q : Poly4) : Poly4 :=
  q.map (fun b => (Mono.add a.1 b.1, a.2 * b.2))

/-- Each bucket is empty or a sum of 2^i partial products. This avoids
repeatedly traversing the full accumulated polynomial during multiplication. -/
private def carryProduct (p : Poly4) : List Poly4 → List Poly4
  | [] => [p]
  | [] :: qs => p :: qs
  | (b :: q) :: qs => [] :: carryProduct (mergeTerms p (b :: q)) qs

private def products (p q : Poly4) : List Poly4 :=
  p.foldr (fun a qs => carryProduct (timesTerm a q) qs) []

def mulNorm (p q : Poly4) : Poly4 :=
  (products (normalize p) (normalize q)).foldr mergeTerms []

def mul := mulNorm

private def divideTerms : Poly4 → Int → Poly4
  | [], _ => []
  | (m, c) :: p, k => (m, c / k) :: divideTerms p k

def divExact (p : Poly4) (k : Int) : Poly4 := normalize (divideTerms p k)

def polyGcd : Poly4 → Nat
  | [] => 0
  | t :: p => Nat.gcd t.2.natAbs (polyGcd p)

def primitiveScale (p : Poly4) : Nat := max 1 (polyGcd p)

def primitive (p : Poly4) : Poly4 := divExact p (primitiveScale p)

def allNonneg (p : Poly4) : Bool :=
  p.all (fun t => decide (0 ≤ t.2))
def isZero (p : Poly4) : Bool := p.all (fun t => t.2 == 0)
def targetMono (deg : Nat) (var : Fin 4) : Mono :=
  ⟨if var.val = 0 then deg else 0, if var.val = 1 then deg else 0,
   if var.val = 2 then deg else 0, if var.val = 3 then deg else 0⟩
def purePos (p : Poly4) (deg : Nat) (var : Fin 4) : Bool :=
  p.any (fun t => t.1 = targetMono deg var && decide (0 < t.2))

theorem evalPoly4_nil (x : Fin 4 → ℝ) : evalPoly4 [] x = 0 := by simp [evalPoly4]
theorem evalPoly4_cons (t : Mono × Int) (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (t :: p) x = termEval t x + evalPoly4 p x := by rfl

theorem evalPoly4_append (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (p ++ q) x = evalPoly4 p x + evalPoly4 q x := by
  induction p with
  | nil => simp [evalPoly4]
  | cons t p ih => simp [evalPoly4, ih, add_assoc]

private theorem eval_emitTerm (t : Mono × Int) (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (emitTerm t p) x = termEval t x + evalPoly4 p x := by
  unfold emitTerm
  split
  · rename_i h
    simp [termEval, h]
  · rfl

private theorem eval_insertWith (t : Mono × Int) (rest : Poly4 → Poly4)
    (x : Fin 4 → ℝ) (v : ℝ) (hr : ∀ q, evalPoly4 (rest q) x = v + evalPoly4 q x)
    (p : Poly4) :
    evalPoly4 (insertWith t rest p) x = termEval t x + (v + evalPoly4 p x) := by
  induction p with
  | nil => rw [insertWith, eval_emitTerm, hr]
  | cons b q ih =>
    rw [insertWith]
    split
    · rw [eval_emitTerm, hr]
    · split
      · rename_i h
        rw [eval_emitTerm, hr, evalPoly4_cons]
        simp only [termEval, h, Int.cast_add]
        ring
      · rw [evalPoly4_cons, ih, evalPoly4_cons]
        ring

theorem evalPoly4_insertTerm (t : Mono × Int) (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (insertTerm t p) x = termEval t x + evalPoly4 p x := by
  simpa [insertTerm] using eval_insertWith t (fun q => q) x 0 (by simp) p

theorem evalPoly4_normalize (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (normalize p) x = evalPoly4 p x := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change evalPoly4 (insertTerm t (normalize p)) x = _
    rw [evalPoly4_insertTerm, ih, evalPoly4_cons]

private theorem eval_mergeTerms (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (mergeTerms p q) x = evalPoly4 p x + evalPoly4 q x := by
  induction p generalizing q with
  | nil => simp [mergeTerms, evalPoly4]
  | cons t p ih =>
    rw [mergeTerms, eval_insertWith t _ x _ ih, evalPoly4_cons, add_assoc]

theorem evalPoly4_addNorm (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (addNorm p q) x = evalPoly4 p x + evalPoly4 q x := by
  rw [addNorm, eval_mergeTerms, evalPoly4_normalize, evalPoly4_normalize]

theorem evalPoly4_add (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (add p q) x = evalPoly4 p x + evalPoly4 q x :=
  evalPoly4_addNorm p q x

theorem evalPoly4_neg (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (neg p) x = -evalPoly4 p x := by
  induction p with
  | nil => simp [neg, evalPoly4]
  | cons t p ih =>
      simp [neg, evalPoly4, termEval, ih]
      ring

theorem evalPoly4_subNorm (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (subNorm p q) x = evalPoly4 p x - evalPoly4 q x := by
  rw [subNorm, evalPoly4_addNorm, evalPoly4_neg, sub_eq_add_neg]

theorem evalPoly4_sub (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (sub p q) x = evalPoly4 p x - evalPoly4 q x :=
  evalPoly4_subNorm p q x

theorem evalPoly4_scale (k : Int) (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (scaleInt k p) x = (k : ℝ) * evalPoly4 p x := by
  induction p with
  | nil => simp [scaleInt, evalPoly4]
  | cons t p ih =>
      simp [scaleInt, eval_emitTerm, evalPoly4, termEval, ih, Int.cast_mul]
      ring

private theorem eval_map_mul (a : Mono × Int) (q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (q.map (fun b => (Mono.add a.1 b.1, a.2 * b.2))) x =
      termEval a x * evalPoly4 q x := by
  induction q with
  | nil => simp [evalPoly4]
  | cons b q ih =>
      simp only [List.map_cons, evalPoly4]
      rw [ih]
      simp [termEval, Mono.eval, Mono.add, Int.cast_mul, pow_add]
      ring

private theorem eval_carryProduct (p : Poly4) (qs : List Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 ((carryProduct p qs).foldr mergeTerms []) x =
      evalPoly4 p x + evalPoly4 (qs.foldr mergeTerms []) x := by
  induction qs generalizing p with
  | nil => simp [carryProduct, eval_mergeTerms]
  | cons q qs ih =>
    cases q with
    | nil => simp [carryProduct, eval_mergeTerms, evalPoly4]
    | cons b q =>
      simp only [carryProduct, List.foldr_cons, eval_mergeTerms, ih, evalPoly4_nil, zero_add,
        add_assoc]

private theorem eval_products (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 ((products p q).foldr mergeTerms []) x = evalPoly4 p x * evalPoly4 q x := by
  induction p with
  | nil => simp [products, evalPoly4]
  | cons a p ih =>
    change evalPoly4 ((carryProduct (timesTerm a q) (products p q)).foldr mergeTerms []) x = _
    rw [eval_carryProduct, ih, timesTerm, eval_map_mul, evalPoly4_cons, add_mul]

theorem evalPoly4_mulNorm (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (mulNorm p q) x = evalPoly4 p x * evalPoly4 q x := by
  rw [mulNorm, eval_products, evalPoly4_normalize, evalPoly4_normalize]

theorem evalPoly4_mul (p q : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (mul p q) x = evalPoly4 p x * evalPoly4 q x :=
  evalPoly4_mulNorm p q x

theorem evalPoly4_divExact (p : Poly4) (k : Int) (_hk : k ≠ 0)
    (hdiv : ∀ t ∈ p, k ∣ t.2) (x : Fin 4 → ℝ) :
    (k : ℝ) * evalPoly4 (divExact p k) x = evalPoly4 p x := by
  rw [divExact, evalPoly4_normalize]
  induction p with
  | nil => simp [divideTerms, evalPoly4]
  | cons t p ih =>
      simp only [divideTerms, evalPoly4]
      have ht : k ∣ t.2 := hdiv t (by simp)
      have hp : ∀ u ∈ p, k ∣ u.2 := by
        intro u hu
        exact hdiv u (by simp [hu])
      have hd : t.2 / k * k = t.2 := Int.ediv_mul_cancel ht
      have hdR : ((t.2 / k : Int) : ℝ) * (k : ℝ) = (t.2 : ℝ) := by
        exact_mod_cast hd
      have hi := ih hp
      dsimp [termEval]
      have hkr : (k : ℝ) * ((t.2 / k : Int) : ℝ) = (t.2 : ℝ) := by
        rw [mul_comm]; exact hdR
      calc
        (k : ℝ) * (((t.2 / k : Int) : ℝ) * Mono.eval t.1 x +
            evalPoly4 (divideTerms p k) x) =
            ((k : ℝ) * ((t.2 / k : Int) : ℝ)) * Mono.eval t.1 x +
              (k : ℝ) * evalPoly4 (divideTerms p k) x := by ring
        _ = (t.2 : ℝ) * Mono.eval t.1 x + evalPoly4 p x := by rw [hkr, hi]

theorem evalPoly4_nonneg {p : Poly4} {x : Fin 4 → ℝ}
    (hp : allNonneg p = true) (hx : ∀ i, 0 ≤ x i) : 0 ≤ evalPoly4 p x := by
  induction p with
  | nil => simp [evalPoly4]
  | cons t p ih =>
      have hs : 0 ≤ t.2 ∧ allNonneg p = true := by simpa [allNonneg] using hp
      rw [evalPoly4_cons]
      have hm : 0 ≤ Mono.eval t.1 x := by
        dsimp [Mono.eval]
        have h0 : 0 ≤ x 0 ^ t.1.e0 := pow_nonneg (hx 0) _
        have h1 : 0 ≤ x 1 ^ t.1.e1 := pow_nonneg (hx 1) _
        have h2 : 0 ≤ x 2 ^ t.1.e2 := pow_nonneg (hx 2) _
        have h3 : 0 ≤ x 3 ^ t.1.e3 := pow_nonneg (hx 3) _
        exact mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3
      exact add_nonneg (mul_nonneg (by exact_mod_cast hs.1) hm) (ih hs.2)

theorem evalPoly4_eq_zero {p : Poly4} {x : Fin 4 → ℝ}
    (hp : isZero p = true) : evalPoly4 p x = 0 := by
  induction p with
  | nil => simp [evalPoly4]
  | cons t p ih =>
      have hs : t.2 = 0 ∧ isZero p = true := by simpa [isZero] using hp
      rw [evalPoly4_cons]
      simp [termEval, hs.1, ih hs.2]

theorem evalPoly4_pos_of_purePos {p : Poly4} {x : Fin 4 → ℝ}
    {deg : Nat} {var : Fin 4}
    (hp : allNonneg p = true) (hx : ∀ i, 0 ≤ x i) (hxv : 0 < x var)
    (hpos : purePos p deg var = true) : 0 < evalPoly4 p x := by
  induction p with
  | nil => simp [purePos] at hpos
  | cons t p ih =>
      have hall : 0 ≤ t.2 ∧ allNonneg p = true := by simpa [allNonneg] using hp
      have hany : (t.1 = targetMono deg var ∧ 0 < t.2) ∨ purePos p deg var = true := by
        simpa [purePos] using hpos
      rw [evalPoly4_cons]
      cases hany with
      | inl h =>
          have hm : 0 < Mono.eval t.1 x := by
            rw [h.1]
            fin_cases var
            · simpa [Mono.eval, targetMono] using (pow_pos hxv deg)
            · simpa [Mono.eval, targetMono] using (pow_pos hxv deg)
            · simpa [Mono.eval, targetMono] using (pow_pos hxv deg)
            · simpa [Mono.eval, targetMono] using (pow_pos hxv deg)
          exact add_pos_of_pos_of_nonneg
            (mul_pos (by exact_mod_cast h.2) hm)
            (evalPoly4_nonneg hall.2 hx)
      | inr h =>
          have ht : 0 ≤ termEval t x := by
            dsimp [termEval]
            have h0 : 0 ≤ x 0 ^ t.1.e0 := pow_nonneg (hx 0) _
            have h1 : 0 ≤ x 1 ^ t.1.e1 := pow_nonneg (hx 1) _
            have h2 : 0 ≤ x 2 ^ t.1.e2 := pow_nonneg (hx 2) _
            have h3 : 0 ≤ x 3 ^ t.1.e3 := pow_nonneg (hx 3) _
            exact mul_nonneg (by exact_mod_cast hall.1)
              (mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3)
          exact add_pos_of_nonneg_of_pos ht (ih hall.2 h)

theorem polyGcd_dvd (p : Poly4) (t : Mono × Int) (ht : t ∈ p) :
    polyGcd p ∣ t.2.natAbs := by
  induction p with
  | nil => simp at ht
  | cons b p ih =>
    rw [polyGcd]
    rcases List.mem_cons.mp ht with rfl | h
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih h)

theorem primitiveScale_pos (p : Poly4) : 0 < primitiveScale p :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem primitiveScale_dvd (p : Poly4) (t : Mono × Int) (ht : t ∈ p) :
    (primitiveScale p : Int) ∣ t.2 := by
  rw [Int.natCast_dvd, primitiveScale]
  rcases le_total 1 (polyGcd p) with h | h
  · rw [max_eq_right h]
    exact polyGcd_dvd p t ht
  · rw [max_eq_left h]
    exact one_dvd _

theorem evalPoly4_primitive (p : Poly4) (x : Fin 4 → ℝ) :
    0 < (primitiveScale p : ℝ) ∧
      (primitiveScale p : ℝ) * evalPoly4 (primitive p) x = evalPoly4 p x := by
  have hp := primitiveScale_pos p
  refine ⟨by exact_mod_cast hp, ?_⟩
  simpa only [primitive, Int.cast_natCast] using
    evalPoly4_divExact p (primitiveScale p) (by omega) (primitiveScale_dvd p) x

theorem primitive_eval (p : Poly4) (x : Fin 4 → ℝ) :
    evalPoly4 (primitive p) x * (primitiveScale p : ℝ) = evalPoly4 p x := by
  rw [mul_comm, (evalPoly4_primitive p x).2]

/-! ## Simplex coordinates and exact edge subdivision -/

/-- The coordinates of the failure point in the unit simplex. -/
noncomputable def pt (s : ScalarState) : Fin 4 → ℝ :=
  if s.large then ![2 * s.b, 2 * s.y, 2 * s.e, 2 * (s.a - 1 / 2)]
  else ![2 * s.r, 2 * (s.b - s.r), 2 * (s.y - s.y0), 2 * s.e]

theorem y0_nonneg (s : ScalarState) : 0 ≤ s.y0 := by
  rw [s.hy0_eq]
  cases h : s.large
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [(s.hregime_small h).1]
  · simp

theorem y_pos (s : ScalarState) : 0 < s.y :=
  lt_of_le_of_lt (y0_nonneg s) s.hy_gt_y0

theorem e_pos (s : ScalarState) : 0 < s.e := by
  rw [s.he_eq]
  exact sub_pos.mpr s.hy_lt_c

theorem pt_nonneg (s : ScalarState) (i : Fin 4) : 0 ≤ pt s i := by
  cases h : s.large
  · have ha := (s.hregime_small h).1
    fin_cases i <;> simp [pt, h] <;>
      linarith [s.hr_pos, s.hr_eq, s.hsum_abc, s.hy_gt_y0, e_pos s]
  · have ha := s.hregime_large h
    fin_cases i <;> simp [pt, h] <;> linarith [s.hb_pos, y_pos s, e_pos s]

theorem pt_sum_one (s : ScalarState) : ∑ i, pt s i = 1 := by
  have h0 := s.hy0_eq
  cases h : s.large <;> simp [pt, h, Fin.sum_univ_four] at h0 ⊢ <;>
    linarith [s.hsum_abc, s.he_eq]

/-- An exact integer tetrahedral cell with a common positive denominator. -/
structure Cell where
  v : Fin 4 → (Fin 4 → Int)
  scale : Nat
  scale_pos : 0 < scale := by decide

def edgeI (e : Edge) : Fin 4 := ⟨e.i, e.valid.1⟩
def edgeJ (e : Edge) : Fin 4 := ⟨e.j, e.valid.2.1⟩

def rootCell : Cell :=
  ⟨fun j i => if j = i then 1 else 0, 1, by decide⟩

def Cell.represents (c : Cell) (p x : Fin 4 → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ (∑ j, x j = 1) ∧
    (∀ i, p i = (∑ j, (c.v j i : ℝ) * x j) / (c.scale : ℝ))

def Cell.covers (c : Cell) (p : Fin 4 → ℝ) : Prop :=
  ∃ x, c.represents p x

theorem rootCell_covers (s : ScalarState) : rootCell.covers (pt s) := by
  refine ⟨pt s, pt_nonneg s, pt_sum_one s, ?_⟩
  intro i
  simp [rootCell, ite_mul]

/-- Replace slot i by (a vᵢ + b vⱼ)/(a+b), keeping a common integer scale. -/
def Cell.replace (c : Cell) (i j : Fin 4) (a b : Nat) (ha : 0 < a) : Cell :=
  ⟨fun k r => if k = i then a * c.v i r + b * c.v j r else ((a + b : Nat) : Int) * c.v k r,
    (a + b) * c.scale, Nat.mul_pos (by omega) c.scale_pos⟩

def Edge.ratioNum (e : Edge) : Nat := if e.twoThirds then 2 else 1

theorem Edge.ratioNum_pos (e : Edge) : 0 < e.ratioNum := by
  unfold ratioNum
  split <;> decide

/-- Both children use precisely (vᵢ + p vⱼ)/(1+p), including when p = 2.
On the right the slot and its coefficient are swapped together. -/
def Cell.divide (c : Cell) (e : Edge) : Cell × Cell :=
  (c.replace (edgeI e) (edgeJ e) 1 e.ratioNum (by decide),
   c.replace (edgeJ e) (edgeI e) e.ratioNum 1 e.ratioNum_pos)

private theorem sum_replace_two {i j : Fin 4} (hij : i ≠ j) (f g : Fin 4 → ℝ)
    (hoff : ∀ k, k ≠ i → k ≠ j → f k = g k)
    (hon : f i + f j = g i + g j) : ∑ k, f k = ∑ k, g k := by
  calc
    ∑ k, f k = ∑ k, (g k + (if k = i then f i - g i else 0) +
          (if k = j then f j - g j else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : k = i
      · subst k
        simp [hij]
      by_cases hj : k = j
      · subst k
        simp [hij.symm]
      · simp [hi, hj, hoff k hi hj]
    _ = ∑ k, g k := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith

private theorem Cell.replace_covers {c : Cell} {p x : Fin 4 → ℝ}
    {i j : Fin 4} (hij : i ≠ j) {a b : Nat} (ha : 0 < a)
    (h : c.represents p x) (hle : (b : ℝ) * x i ≤ a * x j) :
    (c.replace i j a b ha).covers p := by
  obtain ⟨hx, hsum, hp⟩ := h
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hab : 0 < (a : ℝ) + b := by positivity
  let u : Fin 4 → ℝ := fun k => if k = i then ((a : ℝ) + b) * x i / a
    else if k = j then x j - b * x i / a else x k
  have ui : u i = ((a : ℝ) + b) * x i / a := by simp [u]
  have uj : u j = x j - b * x i / a := by simp [u, hij.symm]
  have uk : ∀ k, k ≠ i → k ≠ j → u k = x k := by
    intro k hi hj
    simp [u, hi, hj]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro k
    by_cases hi : k = i
    · rw [hi, ui]
      exact div_nonneg (mul_nonneg hab.le (hx i)) ha'.le
    by_cases hj : k = j
    · rw [hj, uj]
      exact sub_nonneg.mpr ((div_le_iff₀ ha').mpr (by rwa [mul_comm (x j)]))
    · rw [uk k hi hj]
      exact hx k
  · refine (sum_replace_two hij u x uk ?_).trans hsum
    rw [ui, uj]
    field_simp
    ring
  · intro r
    let d := c.replace i j a b ha
    have hnum : ∑ k, (d.v k r : ℝ) * u k =
        ∑ k, ((a : ℝ) + b) * ((c.v k r : ℝ) * x k) := by
      apply sum_replace_two hij
      · intro k hi hj
        rw [uk k hi hj]
        simp [d, Cell.replace, hi, mul_assoc]
      · rw [ui, uj]
        simp [d, Cell.replace, hij.symm]
        field_simp
        ring
    change p r = (∑ k, (d.v k r : ℝ) * u k) / (d.scale : ℝ)
    rw [hp, hnum, ← Finset.mul_sum]
    simp only [d, Cell.replace, Nat.cast_mul, Nat.cast_add]
    rw [mul_div_mul_left _ _ hab.ne']

theorem Cell.divide_covers {c : Cell} {p : Fin 4 → ℝ} (e : Edge)
    (h : c.covers p) : (c.divide e).1.covers p ∨ (c.divide e).2.covers p := by
  obtain ⟨x, hx⟩ := h
  have hij : edgeI e ≠ edgeJ e := fun heq => e.valid.2.2 (congrArg Fin.val heq)
  rcases le_total ((e.ratioNum : ℝ) * x (edgeI e)) (((1 : Nat) : ℝ) * x (edgeJ e)) with h | h
  · exact Or.inl (Cell.replace_covers hij (a := 1) (b := e.ratioNum) (by decide) hx h)
  · exact Or.inr (Cell.replace_covers hij.symm (b := 1) e.ratioNum_pos hx h)

def Cell.toPoly (c : Cell) (i : Fin 4) : Poly4 :=
  normalize [(Mono.basis 0, c.v 0 i), (Mono.basis 1, c.v 1 i),
             (Mono.basis 2, c.v 2 i), (Mono.basis 3, c.v 3 i)]

theorem Cell.eval_toPoly {c : Cell} {p x : Fin 4 → ℝ}
    (h : c.represents p x) (i : Fin 4) :
    evalPoly4 (c.toPoly i) x = (c.scale : ℝ) * p i := by
  have hd : (c.scale : ℝ) ≠ 0 := by exact_mod_cast c.scale_pos.ne'
  rw [h.2.2 i, mul_div_cancel₀ _ hd, Cell.toPoly, evalPoly4_normalize]
  simp [Fin.sum_univ_four, evalPoly4, termEval, Mono.basis, Mono.eval, add_assoc]

/-! ## Homogeneous coordinates and affine rows -/

local infixl:65 " +ₚ " => add
local infixl:65 " -ₚ " => sub
local infixl:70 " *ₚ " => mul
local infixr:73 " •ₚ " => scaleInt

def D_ext : Int := 3 * 50000000000000
def CD_ext : Int := 3 * 3354931486887

theorem D_ext_pos : 0 < (D_ext : ℝ) := by norm_num [D_ext]

theorem CD_ext_eq : (CD_ext : ℝ) = (D_ext : ℝ) * C_ext := by
  norm_num [CD_ext, D_ext, C_ext, C_ext_rat]

theorem D_ext_third : ((D_ext / 3 : Int) : ℝ) = (D_ext : ℝ) / 3 := by
  norm_num [D_ext]

/-- Homogeneous forms in the local barycentric coordinates. The letter N
denotes twice the sum of the four unnormalized coordinates. -/
structure Forms where
  half : Poly4
  N : Poly4
  a : Poly4
  b : Poly4
  c : Poly4
  d : Poly4
  r : Poly4
  y : Poly4
  y0 : Poly4
  e : Poly4
  P : Poly4
  R : Poly4
  cost : Poly4

def Forms.make (indep large : Bool) (half b c e : Poly4) : Forms :=
  let N := 2 •ₚ half
  let a := N -ₚ b -ₚ c
  ⟨half, N, a, b, c, N -ₚ c, half -ₚ c, c -ₚ e, if large then [] else half -ₚ a,
    e, if indep then a else b, if indep then b else a, CD_ext •ₚ (N *ₚ N)⟩

def Cell.forms (cell : Cell) (indep large : Bool) : Forms :=
  let u := cell.toPoly 0
  let v := cell.toPoly 1
  let w := cell.toPoly 2
  let t := cell.toPoly 3
  let half := u +ₚ v +ₚ w +ₚ t
  if large then Forms.make indep large half u (v +ₚ w) w
  else Forms.make indep large half (u +ₚ v) (v +ₚ w +ₚ t) t

/-- All forms are evaluated at the *same* barycentric witness. -/
structure Forms.Eval (f : Forms) (s : ScalarState) (x : Fin 4 → ℝ) (n : ℝ) : Prop where
  pos : 0 < n
  half : evalPoly4 f.half x = n * (1 / 2)
  N : evalPoly4 f.N x = n
  a : evalPoly4 f.a x = n * s.a
  b : evalPoly4 f.b x = n * s.b
  c : evalPoly4 f.c x = n * s.c
  d : evalPoly4 f.d x = n * s.d
  r : evalPoly4 f.r x = n * s.r
  y : evalPoly4 f.y x = n * s.y
  y0 : evalPoly4 f.y0 x = n * s.y0
  e : evalPoly4 f.e x = n * (s.c - s.y)
  P : evalPoly4 f.P x = n * (if s.indep then s.a else s.b)
  R : evalPoly4 f.R x = n * (if s.indep then s.b else s.a)
  cost : evalPoly4 f.cost x = (D_ext : ℝ) * n ^ 2 * C_ext

private theorem Forms.eval_make {s : ScalarState} {x : Fin 4 → ℝ} {n : ℝ}
    {half b c e : Poly4} (hn : 0 < n) (hh : evalPoly4 half x = n * (1 / 2))
    (hb : evalPoly4 b x = n * s.b) (hc : evalPoly4 c x = n * s.c)
    (he : evalPoly4 e x = n * (s.c - s.y)) :
    (Forms.make s.indep s.large half b c e).Eval s x n := by
  have hN : evalPoly4 (2 •ₚ half) x = n := by rw [evalPoly4_scale, hh]; norm_num; ring
  have ha : evalPoly4 (2 •ₚ half -ₚ b -ₚ c) x = n * s.a := by
    rw [evalPoly4_sub, evalPoly4_sub, hN, hb, hc]
    linear_combination -n * s.hsum_abc
  refine ⟨hn, hh, hN, ha, hb, hc, ?_, ?_, ?_, ?_, he, ?_, ?_, ?_⟩
  · simp only [make, evalPoly4_sub, hN, hc, s.hd_eq]
    ring
  · simp only [make, evalPoly4_sub, hh, hc, s.hr_eq]
    ring
  · simp only [make, evalPoly4_sub, hc, he]
    ring
  · simp only [make, s.hy0_eq]
    split
    · simp [evalPoly4_nil]
    · rw [evalPoly4_sub, hh, ha]
      ring
  · simp only [make]
    split <;> first | exact ha | exact hb
  · simp only [make]
    split <;> first | exact ha | exact hb
  · simp only [make, evalPoly4_scale, evalPoly4_mul, hh, CD_ext_eq, Int.cast_ofNat]
    ring

theorem Cell.eval_forms {cell : Cell} {s : ScalarState} {x : Fin 4 → ℝ}
    (h : cell.represents (pt s) x) :
    (cell.forms s.indep s.large).Eval s x (2 * cell.scale) := by
  have hn : 0 < (2 : ℝ) * cell.scale := by
    have := cell.scale_pos
    positivity
  have hh : evalPoly4 (cell.toPoly 0 +ₚ cell.toPoly 1 +ₚ cell.toPoly 2 +ₚ cell.toPoly 3) x =
      (2 * cell.scale : ℝ) * (1 / 2) := by
    have hsum := pt_sum_one s
    rw [Fin.sum_univ_four] at hsum
    simp only [evalPoly4_add, eval_toPoly h]
    linear_combination (cell.scale : ℝ) * hsum
  have h0 := s.hy0_eq
  unfold forms
  dsimp only
  split
  · rename_i hl
    refine Forms.eval_make hn hh ?_ ?_ ?_ <;>
      simp [evalPoly4_add, eval_toPoly h, pt, hl, s.he_eq] <;> ring
  · rename_i hl
    simp [hl] at h0
    refine Forms.eval_make hn hh ?_ ?_ ?_ <;>
      simp [evalPoly4_add, eval_toPoly h, pt, hl, s.he_eq, s.hr_eq, h0] <;>
      first | ring1 | linear_combination (2 * (cell.scale : ℝ)) * s.hsum_abc

/-- Degree and the four coefficient polynomials of L + Gg + Hh + Zz. -/
structure PolyRow where
  deg : Nat
  L : Poly4
  G : Poly4
  H : Poly4
  Z : Poly4

namespace PolyRow

def plus (u v : PolyRow) : PolyRow :=
  ⟨u.deg, u.L +ₚ v.L, u.G +ₚ v.G, u.H +ₚ v.H, u.Z +ₚ v.Z⟩

def times (u : PolyRow) (p : Poly4) (d : Nat) : PolyRow :=
  ⟨u.deg + d, u.L *ₚ p, u.G *ₚ p, u.H *ₚ p, u.Z *ₚ p⟩

def scale (u : PolyRow) (k : Int) : PolyRow :=
  ⟨u.deg, k •ₚ u.L, k •ₚ u.G, k •ₚ u.H, k •ₚ u.Z⟩

def shift (u : PolyRow) (f : Poly4) : PolyRow :=
  {u with L := u.L +ₚ f, Z := u.Z -ₚ 4 •ₚ f}

def zeroEnd (u : PolyRow) : PolyRow := {u with Z := []}

def thirdEnd (u : PolyRow) : PolyRow :=
  ⟨u.deg, 3 •ₚ u.L +ₚ u.Z, 3 •ₚ u.G, 3 •ₚ u.H, []⟩

def eval0 (u : PolyRow) (x : Fin 4 → ℝ) (g h : ℝ) : ℝ :=
  evalPoly4 u.L x + evalPoly4 u.G x * g + evalPoly4 u.H x * h

def eval (u : PolyRow) (x : Fin 4 → ℝ) (g h z : ℝ) : ℝ :=
  u.eval0 x g h + evalPoly4 u.Z x * z

variable (u v : PolyRow) (x : Fin 4 → ℝ) (g h z : ℝ)

theorem eval_plus : (u.plus v).eval x g h z = u.eval x g h z + v.eval x g h z := by
  simp only [plus, eval, eval0, evalPoly4_add]
  ring

theorem eval_times (p : Poly4) (d : Nat) :
    (u.times p d).eval x g h z = u.eval x g h z * evalPoly4 p x := by
  simp only [times, eval, eval0, evalPoly4_mul]
  ring

theorem eval_scale (k : Int) :
    (u.scale k).eval x g h z = (k : ℝ) * u.eval x g h z := by
  simp only [scale, eval, eval0, evalPoly4_scale]
  ring

theorem eval_shift (f : Poly4) :
    (u.shift f).eval x g h z = u.eval x g h z + evalPoly4 f x * (1 - 4 * z) := by
  simp only [shift, eval, eval0, evalPoly4_add, evalPoly4_sub, evalPoly4_scale, Int.cast_ofNat]
  ring

theorem eval_zeroEnd : u.zeroEnd.eval x g h z = u.eval0 x g h := by
  simp [zeroEnd, eval, eval0, evalPoly4_nil]

theorem eval0_thirdEnd :
    u.thirdEnd.eval0 x g h = 3 * u.eval0 x g h + evalPoly4 u.Z x := by
  simp only [thirdEnd, eval0, evalPoly4_add, evalPoly4_scale, Int.cast_ofNat]
  ring

theorem eval_thirdEnd : u.thirdEnd.eval x g h z = 3 * u.eval0 x g h + evalPoly4 u.Z x := by
  rw [eval, eval0_thirdEnd]
  simp [thirdEnd, evalPoly4_nil]

end PolyRow

/-! ## The twenty exterior slots -/

namespace Forms

/-- Homogenized χ, with the marked independent side selected by the low bit. -/
def chiPoly (indep : Bool) (x t : Poly4) : Poly4 :=
  let q := if indep then t else x
  q *ₚ q

def density (f : Forms) : PolyRow :=
  ⟨2, D_ext •ₚ (f.d *ₚ f.c) -ₚ 4 •ₚ f.cost,
    D_ext •ₚ (f.R *ₚ f.R), D_ext •ₚ (f.a *ₚ f.b), (-D_ext) •ₚ (f.c *ₚ f.c)⟩

def left (f : Forms) (indep : Bool) (q : Poly4) : PolyRow :=
  let m := f.half -ₚ q
  ⟨2, D_ext •ₚ (m *ₚ q) -ₚ f.cost, D_ext •ₚ (chiPoly indep m []), [],
    D_ext •ₚ (q *ₚ q)⟩

def right (f : Forms) (indep : Bool) (q : Poly4) : PolyRow :=
  let n := f.a -ₚ (f.half -ₚ q)
  let e := f.c -ₚ q
  ⟨2, D_ext •ₚ ((n +ₚ f.b) *ₚ e) -ₚ f.cost, D_ext •ₚ (chiPoly indep n f.b),
    D_ext •ₚ (n *ₚ f.b), D_ext •ₚ (e *ₚ (e -ₚ 2 •ₚ f.c))⟩

def other (f : Forms) (indep : Bool) : PolyRow :=
  ⟨3, f.b *ₚ (D_ext •ₚ (f.r *ₚ f.c) -ₚ f.cost),
    D_ext •ₚ (f.b *ₚ chiPoly indep [] f.r), [],
    D_ext •ₚ (f.c *ₚ f.c *ₚ (f.b -ₚ 2 •ₚ f.r))⟩

def initial (f : Forms) (indep : Bool) : PolyRow :=
  let u := f.right indep f.y0
  {u with L := u.L +ₚ D_ext •ₚ ((f.half -ₚ f.y0) *ₚ (f.c -ₚ f.y0))}

/-- Slots 0–9. In 4–8 the two opposite cut multipliers cancel the missing
cross-edge density. Each summand has the displayed common degree. -/
def base (f : Forms) (indep : Bool) : Nat → PolyRow
  | 0 => f.density
  | 1 => f.left indep f.y
  | 2 => f.left indep f.c
  | 3 => ((f.left indep f.y).times f.e 1).plus ((f.right indep f.y).times f.y 1)
  | 4 => ((f.left indep f.y).times ((f.half -ₚ f.y0) *ₚ (f.c -ₚ f.y0)) 2).plus
      ((f.right indep f.y0).times ((f.half -ₚ f.y) *ₚ f.y) 2)
  | 5 => ((f.left indep f.c).times ((f.half -ₚ f.y) *ₚ f.e) 2).plus
      ((f.right indep f.y).times (f.r *ₚ f.c) 2)
  | 6 => ((f.left indep f.c).times ((f.half -ₚ f.y0) *ₚ (f.c -ₚ f.y0)) 2).plus
      ((f.right indep f.y0).times (f.r *ₚ f.c) 2)
  | 7 => ((f.left indep f.y).times (f.a *ₚ f.r *ₚ f.c) 3).plus
      ((f.other indep).times ((f.half -ₚ f.y) *ₚ f.y) 2)
  | 8 => ((f.left indep f.c).times (f.a *ₚ f.r *ₚ f.c) 3).plus
      ((f.other indep).times (f.r *ₚ f.c) 2)
  | _ => f.initial indep

def kappa (f : Forms) : Nat → Poly4
  | 0 => f.c
  | 1 | 2 => []
  | 3 => f.e *ₚ f.y
  | 4 => (f.half -ₚ f.y) *ₚ f.y *ₚ (f.c -ₚ f.y0)
  | 5 => f.r *ₚ f.c *ₚ f.e
  | 6 => f.r *ₚ f.c *ₚ (f.c -ₚ f.y0)
  | 7 => (f.half -ₚ f.y) *ₚ f.y *ₚ (f.r *ₚ f.c)
  | 8 => f.r *ₚ f.c *ₚ (f.r *ₚ f.c)
  | _ => f.c -ₚ f.y0

def domain (f : Forms) : Poly4 := f.N -ₚ 3 •ₚ f.c

def row (f : Forms) (indep : Bool) (idx : Nat) : PolyRow :=
  let j := idx % 10
  let u := f.base indep j
  if idx < 10 then u
  else u.shift ((D_ext / 3) •ₚ (f.kappa j *ₚ f.domain))

variable {f : Forms} {s : ScalarState} {x : Fin 4 → ℝ} {n : ℝ}

theorem eval_domain (hf : f.Eval s x n) :
    evalPoly4 f.domain x = n * (1 - 3 * s.c) := by
  rw [domain, evalPoly4_sub, hf.N, evalPoly4_scale, hf.c]
  push_cast
  ring

private theorem eval_chiPoly {p q : Poly4} {a b : ℝ}
    (hp : evalPoly4 p x = n * a) (hq : evalPoly4 q x = n * b) (indep : Bool) :
    evalPoly4 (chiPoly indep p q) x = n ^ 2 * chi indep a b := by
  cases indep <;> simp [chiPoly, chi, evalPoly4_mul, hp, hq] <;> ring

private theorem eval_density (hf : f.Eval s x n) (g h z : ℝ) :
    f.density.eval x g h z =
      (D_ext : ℝ) * n ^ 2 * rowJ C_ext s.a s.b s.c s.d (if s.indep then s.b else s.a) g h z := by
  simp only [density, PolyRow.eval, PolyRow.eval0, evalPoly4_scale, evalPoly4_sub,
    evalPoly4_mul, hf.cost, hf.d, hf.c, hf.b, hf.a, hf.R, rowJ, Int.cast_neg, Int.cast_ofNat]
  ring

private theorem eval_left (hf : f.Eval s x n) {q : Poly4} {y : ℝ}
    (hq : evalPoly4 q x = n * y) (g h z : ℝ) :
    (f.left s.indep q).eval x g h z = (D_ext : ℝ) * n ^ 2 * rowL s.indep C_ext y g z := by
  have hm : evalPoly4 (f.half -ₚ q) x = n * (1 / 2 - y) := by
    rw [evalPoly4_sub, hf.half, hq, mul_sub]
  have hz : evalPoly4 [] x = n * 0 := by simp [evalPoly4_nil]
  simp only [left, PolyRow.eval, PolyRow.eval0, evalPoly4_scale, evalPoly4_mul,
    eval_chiPoly hm hz, evalPoly4_sub, hf.half, hq, hf.cost, evalPoly4_nil, rowL]
  ring

private theorem eval_right (hf : f.Eval s x n) {q : Poly4} {y : ℝ}
    (hq : evalPoly4 q x = n * y) (g h z : ℝ) :
    (f.right s.indep q).eval x g h z =
      (D_ext : ℝ) * n ^ 2 * rowU s.indep C_ext s.a s.b s.c y g h z := by
  have hn : evalPoly4 (f.a -ₚ (f.half -ₚ q)) x = n * (s.a - (1 / 2 - y)) := by
    rw [evalPoly4_sub, evalPoly4_sub, hf.half, hf.a, hq, mul_sub, mul_sub]
  simp only [right, PolyRow.eval, PolyRow.eval0, evalPoly4_scale, evalPoly4_mul,
    eval_chiPoly hn hf.b, evalPoly4_sub, evalPoly4_add, hf.half, hf.a, hf.b, hf.c, hq,
    hf.cost, rowU, Int.cast_ofNat]
  ring

private theorem eval_other (hf : f.Eval s x n) (g h z : ℝ) :
    (f.other s.indep).eval x g h z =
      (D_ext : ℝ) * n ^ 3 * rowV s.indep C_ext s.b s.c s.r g z := by
  have hz : evalPoly4 [] x = n * 0 := by simp [evalPoly4_nil]
  simp only [other, PolyRow.eval, PolyRow.eval0, evalPoly4_scale, evalPoly4_mul,
    eval_chiPoly hz hf.r, evalPoly4_sub, hf.b, hf.c, hf.r, hf.cost, evalPoly4_nil,
    rowV, Int.cast_ofNat]
  ring

private theorem eval_initial (hf : f.Eval s x n) (g h z : ℝ) :
    (f.initial s.indep).eval x g h z = (D_ext : ℝ) * n ^ 2 *
      (rowU s.indep C_ext s.a s.b s.c s.y0 g h z + (1 / 2 - s.y0) * (s.c - s.y0)) := by
  rw [mul_add, ← eval_right hf hf.y0]
  simp only [initial, PolyRow.eval, PolyRow.eval0, evalPoly4_add, evalPoly4_scale,
    evalPoly4_mul, evalPoly4_sub, hf.half, hf.y0, hf.c]
  ring

private def degree : Nat → Nat
  | 3 => 3
  | 4 | 5 | 6 => 4
  | 7 | 8 => 5
  | _ => 2

private theorem deg_base (f : Forms) (indep : Bool) (j : Nat) (hj : j < 10) :
    (f.base indep j).deg = degree j := by interval_cases j <;> rfl

set_option maxHeartbeats 1200000 in
private theorem eval_base (hf : f.Eval s x n) (j : Nat) (hj : j < 10) (g h z : ℝ) :
    (f.base s.indep j).eval x g h z = (D_ext : ℝ) * n ^ degree j *
      baseRowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 g h z j := by
  interval_cases j <;>
    simp only [base, degree, baseRowVal, PolyRow.eval_plus, PolyRow.eval_times, eval_density hf,
      eval_left hf hf.y, eval_left hf hf.c, eval_right hf hf.y, eval_right hf hf.y0,
      eval_other hf, eval_initial hf, evalPoly4_mul, evalPoly4_sub, hf.half, hf.a,
      hf.y, hf.y0, hf.c, hf.e, hf.r] <;> ring

set_option maxHeartbeats 600000 in
private theorem eval_kappa (hf : f.Eval s x n) (j : Nat) (hj : j < 10) :
    evalPoly4 (f.kappa j) x * n = n ^ degree j * rowKappa s.c s.r s.y s.y0 j := by
  interval_cases j <;>
    simp only [kappa, degree, rowKappa, evalPoly4_mul, evalPoly4_sub, evalPoly4_nil,
      hf.half, hf.y, hf.y0, hf.c, hf.e, hf.r] <;> ring

theorem eval_row (hf : f.Eval s x n) (idx : Nat) (g h z : ℝ) :
    (f.row s.indep idx).eval x g h z =
      (D_ext : ℝ) * n ^ (f.row s.indep idx).deg *
      rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 g h z idx := by
  have hj : idx % 10 < 10 := Nat.mod_lt _ (by decide)
  have hd := deg_base f s.indep _ hj
  unfold row rowVal
  dsimp only
  split
  · rw [hd, eval_base hf _ hj]
  · rw [PolyRow.eval_shift, eval_base hf _ hj, evalPoly4_scale, evalPoly4_mul,
      D_ext_third, eval_domain hf]
    simp only [PolyRow.shift, hd]
    linear_combination (D_ext : ℝ) * (1 / 3 - s.c) * (1 - 4 * z) * eval_kappa hf _ hj

end Forms

def rowPoly (indep large : Bool) (cell : Cell) (idx : Nat) : PolyRow :=
  (cell.forms indep large).row indep idx

/-- The equality holds even before the triangle-domain check. That check
is needed only to invoke the strict row premise for the selected slot. -/
theorem eval_rowPoly {s : ScalarState} {cell : Cell} {x : Fin 4 → ℝ}
    (hx : cell.represents (pt s) x) (idx : Nat) :
    let u := rowPoly s.indep s.large cell idx
    let d := (D_ext : ℝ) * (2 * (cell.scale : ℝ)) ^ u.deg
    0 < d ∧ u.eval x s.g s.h s.z = d *
      rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z idx := by
  have hf := Cell.eval_forms hx
  exact ⟨mul_pos D_ext_pos (pow_pos hf.pos _), Forms.eval_row hf idx s.g s.h s.z⟩

/-! ## Threshold comparison and strict z coefficients -/

section

/-- One choice of barycentric coordinates simultaneously realizes every row. -/
theorem eval_rowPoly_of_covers {s : ScalarState} {cell : Cell} (hc : cell.covers (pt s)) :
    ∃ x, cell.represents (pt s) x ∧ ∀ j, ∃ d : ℝ, 0 < d ∧
      (rowPoly s.indep s.large cell j).eval x s.g s.h s.z =
        d * rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z j := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨x, hx, fun j => ⟨_, eval_rowPoly hx j⟩⟩

/-- Lowering the exterior threshold increases each underlying cut expression.
All the cut multipliers on the open path are nonnegative. -/
private theorem base_mono (s : ScalarState) (j : Nat) (hj : j < 10) :
    baseRowVal s.indep C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z j ≤
      baseRowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z j := by
  have hL (q : ℝ) : rowL s.indep C_cert q s.g s.z ≤ rowL s.indep C_ext q s.g s.z := by
    unfold rowL
    linarith only [C_ext_lt_C_cert]
  have hU (q : ℝ) :
      rowU s.indep C_cert s.a s.b s.c q s.g s.h s.z ≤
        rowU s.indep C_ext s.a s.b s.c q s.g s.h s.z := by
    unfold rowU
    linarith only [C_ext_lt_C_cert]
  have hV : rowV s.indep C_cert s.b s.c s.r s.g s.z ≤
      rowV s.indep C_ext s.b s.c s.r s.g s.z := by
    unfold rowV
    linarith only [mul_lt_mul_of_pos_left C_ext_lt_C_cert s.hb_pos]
  have hy : 0 ≤ s.y := (y_pos s).le
  have he : 0 ≤ s.c - s.y := sub_nonneg.mpr s.hy_lt_c.le
  have he0 : 0 ≤ s.c - s.y0 := sub_nonneg.mpr (s.hy_gt_y0.trans s.hy_lt_c).le
  have hm : 0 ≤ 1 / 2 - s.y := by linarith [s.hr_pos, s.hr_eq, s.hy_lt_c]
  have hm0 : 0 ≤ 1 / 2 - s.y0 := by linarith [s.hy_gt_y0]
  have hm0e0 := mul_nonneg hm0 he0
  have hmy := mul_nonneg hm hy
  have hrc := mul_nonneg s.hr_pos.le s.hc_pos.le
  have harc := mul_nonneg (mul_nonneg s.ha_pos.le s.hr_pos.le) s.hc_pos.le
  interval_cases j <;> simp only [baseRowVal]
  · unfold rowJ
    linarith only [C_ext_lt_C_cert]
  · exact hL _
  · exact hL _
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) he) (mul_le_mul_of_nonneg_left (hU _) hy)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) hm0e0) (mul_le_mul_of_nonneg_left (hU _) hmy)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) (mul_nonneg hm he))
      (mul_le_mul_of_nonneg_left (hU _) hrc)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) hm0e0) (mul_le_mul_of_nonneg_left (hU _) hrc)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) harc) (mul_le_mul_of_nonneg_left hV hmy)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL _) harc) (mul_le_mul_of_nonneg_left hV hrc)
  · exact add_le_add_left (hU _) _

theorem rowVal_ext_pos_of_cert (s : ScalarState) (idx : Nat)
    (hp : 0 < rowVal s.indep C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z idx) :
    0 < rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z idx := by
  refine lt_of_lt_of_le hp ?_
  have hm := base_mono s (idx % 10) (Nat.mod_lt _ (by decide))
  unfold rowVal
  dsimp only
  split
  · exact hm
  · exact add_le_add_left hm _

/-- Rows 11 and 12 are already excluded by the Row type. -/
def rowOK (large : Bool) (f : Forms) (r : Row) : Bool :=
  let j := r.index
  decide (large = true → j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 17 ∧ j ≠ 18) &&
    (decide (j < 10) || allNonneg f.domain)

variable {s : ScalarState} {cell : Cell} {x : Fin 4 → ℝ}

/-- For a shifted slot the cell-wide check gives the triangle domain.
The remaining deficit after subtracting the triangle charge is nonnegative. -/
theorem row_domain (hx : cell.represents (pt s) x) {r : Row}
    (hok : rowOK s.large (cell.forms s.indep s.large) r = true) (hj : 10 ≤ r.index) :
    s.c ≤ 1 / 3 ∧ 0 ≤ s.delta - (1 / 3 - s.c) * (4 * s.z - 1) := by
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  have ha : allNonneg (cell.forms s.indep s.large).domain = true :=
    hok.2.resolve_left (not_lt.mpr hj)
  have h := evalPoly4_nonneg ha hx.1
  have hf := Cell.eval_forms hx
  rw [Forms.eval_domain hf] at h
  have hthird : s.c ≤ 1 / 3 := by linarith only [nonneg_of_mul_nonneg_right h hf.pos]
  exact ⟨hthird, by linarith only [s.htriangle hthird]⟩

theorem row_pos (hx : cell.represents (pt s) x) {r : Row}
    (hok : rowOK s.large (cell.forms s.indep s.large) r = true) :
    0 < (rowPoly s.indep s.large cell r.index).eval x s.g s.h s.z := by
  have ht := row_domain hx hok
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hp := s.hrows r.index r.valid.1 r.valid.2.1 r.valid.2.2
    hok.1 (fun hj => (ht hj).1)
  obtain ⟨hd, he⟩ := eval_rowPoly hx r.index
  rw [he]
  exact mul_pos hd (rowVal_ext_pos_of_cert s r.index hp)

/-- Extract the actual z coefficient by differencing the two affine evaluations. -/
private noncomputable def slope (s : ScalarState) (j : Nat) : ℝ :=
  rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 0 0 1 j -
    rowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 0 0 0 j

private theorem eval_Z (hx : cell.represents (pt s) x) (j : Nat) :
    let u := rowPoly s.indep s.large cell j
    evalPoly4 u.Z x = (D_ext : ℝ) * (2 * (cell.scale : ℝ)) ^ u.deg * slope s j := by
  let u := rowPoly s.indep s.large cell j
  have h : evalPoly4 u.Z x = u.eval x 0 0 1 - u.eval x 0 0 0 := by
    simp [PolyRow.eval]
  have hf := Cell.eval_forms hx
  dsimp only
  rw [h]
  unfold u rowPoly slope
  rw [Forms.eval_row hf, Forms.eval_row hf, mul_sub]

def StrictLeft (i : Nat) : Prop := i = 1 ∨ i = 2
def StrictRight (j : Nat) : Prop := j = 0 ∨ j = 3 ∨ j = 9 ∨ j = 10 ∨ j = 13 ∨ j = 19

instance (i : Nat) : Decidable (StrictLeft i) := by unfold StrictLeft; infer_instance
instance (j : Nat) : Decidable (StrictRight j) := by unfold StrictRight; infer_instance

theorem strict_left (hx : cell.represents (pt s) x) {i : Nat} (hi : StrictLeft i) :
    0 < evalPoly4 (rowPoly s.indep s.large cell i).Z x := by
  rw [eval_Z hx i]
  refine mul_pos (mul_pos D_ext_pos (pow_pos (Cell.eval_forms hx).pos _)) ?_
  rcases hi with rfl | rfl
  · simpa [slope, rowVal, baseRowVal, rowL] using pow_pos (y_pos s) 2
  · simpa [slope, rowVal, baseRowVal, rowL] using pow_pos s.hc_pos 2

private theorem strict_right_base (s : ScalarState) {j : Nat} (hj : j = 0 ∨ j = 3 ∨ j = 9) :
    baseRowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 0 0 1 j -
      baseRowVal s.indep C_ext s.a s.b s.c s.d s.r s.y s.y0 0 0 0 j < 0 ∧
      0 ≤ rowKappa s.c s.r s.y s.y0 j := by
  have hc := s.hc_pos
  have hy := y_pos s
  have he := sub_pos.mpr s.hy_lt_c
  have he0 := sub_pos.mpr (s.hy_gt_y0.trans s.hy_lt_c)
  rcases hj with rfl | rfl | rfl <;> simp only [baseRowVal, rowKappa]
  · refine ⟨?_, hc.le⟩
    unfold rowJ
    linarith only [pow_pos hc 2]
  · refine ⟨?_, (mul_pos he hy).le⟩
    unfold rowL rowU
    linarith only [mul_pos (mul_pos hc he) hy]
  · refine ⟨?_, he0.le⟩
    unfold rowU
    linarith only [mul_pos he0 (add_pos_of_pos_of_nonneg hc (y0_nonneg s))]

theorem strict_right (hx : cell.represents (pt s) x) {j : Nat} (hj : StrictRight j)
    (ht : 10 ≤ j → s.c ≤ 1 / 3) :
    0 < evalPoly4 (neg (rowPoly s.indep s.large cell j).Z) x := by
  rw [evalPoly4_neg, eval_Z hx j, neg_pos]
  refine mul_neg_of_pos_of_neg (mul_pos D_ext_pos (pow_pos (Cell.eval_forms hx).pos _)) ?_
  have hb : j % 10 = 0 ∨ j % 10 = 3 ∨ j % 10 = 9 := by
    unfold StrictRight at hj
    omega
  obtain ⟨hbase, hk⟩ := strict_right_base s hb
  unfold slope rowVal
  dsimp only
  split
  · exact hbase
  · rename_i h
    have hf := mul_nonneg hk (sub_nonneg.mpr (ht (le_of_not_gt h)))
    linarith only [hbase, hf]

end

/-! ## Strictness on simplex faces -/

def all4 (f : Fin 4 → Bool) : Bool := f 0 && f 1 && f 2 && f 3

theorem all4_true {f : Fin 4 → Bool} (h : all4 f = true) (i : Fin 4) : f i = true := by
  simp only [all4, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- A monomial survives on a simplex face if its positive exponents
refer only to coordinates on that face. -/
def Mono.live (m : Mono) (I : Fin 4 → Bool) : Bool :=
  (m.e0 == 0 || I 0) && (m.e1 == 0 || I 1) &&
  (m.e2 == 0 || I 2) && (m.e3 == 0 || I 3)

def live (p : Poly4) (I : Fin 4 → Bool) : Bool :=
  p.any fun t => decide (0 < t.2) && t.1.live I

private theorem positive_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b := by
  rw [mul_pos_iff]
  simp [not_lt.mpr ha, not_lt.mpr hb]

private theorem positive_power {a : ℝ} (ha : 0 ≤ a) (n : Nat) :
    0 < a ^ n ↔ n = 0 ∨ 0 < a := by
  rcases ha.eq_or_lt with h | h
  · subst a
    cases n <;> simp
  · simp [h, pow_pos h n]

private theorem eval_mono_live {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) (m : Mono) :
    0 < m.eval x ↔ m.live (fun i => decide (0 < x i)) = true := by
  have h0 := pow_nonneg (hx 0) m.e0
  have h1 := pow_nonneg (hx 1) m.e1
  have h2 := pow_nonneg (hx 2) m.e2
  have h3 := pow_nonneg (hx 3) m.e3
  rw [Mono.eval, positive_product (mul_nonneg (mul_nonneg h0 h1) h2) h3,
    positive_product (mul_nonneg h0 h1) h2, positive_product h0 h1]
  simp only [positive_power (hx _), Mono.live, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]

theorem eval_live {p : Poly4} {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hp : allNonneg p = true) :
    0 < evalPoly4 p x ↔ live p (fun i => decide (0 < x i)) = true := by
  induction p with
  | nil => simp [evalPoly4_nil, live]
  | cons t p ih =>
    have hs : 0 ≤ t.2 ∧ allNonneg p = true := by simpa [allNonneg] using hp
    have ht : 0 ≤ (t.2 : ℝ) := by exact_mod_cast hs.1
    have hm : 0 ≤ t.1.eval x := mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (hx 0) _) (pow_nonneg (hx 1) _)) (pow_nonneg (hx 2) _)) (pow_nonneg (hx 3) _)
    have hadd : 0 < termEval t x + evalPoly4 p x ↔ 0 < termEval t x ∨ 0 < evalPoly4 p x := by
      have hterm : 0 ≤ termEval t x := mul_nonneg ht hm
      have hrest := evalPoly4_nonneg hs.2 hx
      constructor
      · exact fun h => (lt_or_ge 0 (termEval t x)).imp_right (fun h' => by linarith)
      · exact Or.rec (fun h => add_pos_of_pos_of_nonneg h hrest)
          (fun h => add_pos_of_nonneg_of_pos hterm h)
    rw [evalPoly4_cons, hadd, ih hs.2, termEval, positive_product ht hm, eval_mono_live hx]
    simp [live]

private def both (f : Bool → Bool) : Bool := f false && f true

private theorem both_true {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  cases b
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

private def allFaces (f : (Fin 4 → Bool) → Bool) : Bool :=
  both fun a => both fun b => both fun c => both fun d => f ![a,b,c,d]

private theorem allFaces_true {f : (Fin 4 → Bool) → Bool} (h : allFaces f = true)
    (I : Fin 4 → Bool) : f I = true := by
  have he : ![I 0, I 1, I 2, I 3] = I := by funext i; fin_cases i <;> rfl
  exact he ▸ both_true (both_true (both_true (both_true h (I 0)) (I 1)) (I 2)) (I 3)

def faceStrict (f : Forms) (lo hi : Poly4) : Bool :=
  allNonneg f.r && allNonneg f.b && allNonneg f.e && allNonneg (sub f.y f.y0) &&
    allFaces fun I =>
      !(live f.r I && live f.b I && live f.e I && live (sub f.y f.y0) I) ||
        live lo I || live hi I

private theorem face_strict_sound {f : Forms} {s : ScalarState} {x : Fin 4 → ℝ} {n : ℝ}
    (hf : f.Eval s x n) (hx : ∀ i, 0 ≤ x i) {lo hi : Poly4}
    (hl : allNonneg lo = true) (hh : allNonneg hi = true) (h : faceStrict f lo hi = true) :
    0 < evalPoly4 lo x ∨ 0 < evalPoly4 hi x := by
  simp only [faceStrict, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hr, hb⟩, he⟩, hy⟩, hfaces⟩ := h
  have hr' := (eval_live hx hr).mp (by rw [hf.r]; exact mul_pos hf.pos s.hr_pos)
  have hb' := (eval_live hx hb).mp (by rw [hf.b]; exact mul_pos hf.pos s.hb_pos)
  have he' := (eval_live hx he).mp (by rw [hf.e]; exact mul_pos hf.pos (sub_pos.mpr s.hy_lt_c))
  have hy' := (eval_live hx hy).mp (by
    rw [evalPoly4_sub, hf.y, hf.y0, ← mul_sub]
    exact mul_pos hf.pos (sub_pos.mpr s.hy_gt_y0))
  have ha := allFaces_true hfaces (fun i => decide (0 < x i))
  rw [eval_live hx hl, eval_live hx hh]
  simpa [hr', hb', he', hy'] using ha

def strictPair (f : Forms) (i j : Row) (u v : PolyRow) : Bool :=
  decide (StrictLeft i.index) || decide (StrictRight j.index) ||
    (all4 fun k => purePos u.Z u.deg k || purePos (neg v.Z) v.deg k) ||
    faceStrict f u.Z (neg v.Z)

theorem strictPair_sound {s : ScalarState} {cell : Cell} {x : Fin 4 → ℝ}
    (hx : cell.represents (pt s) x) {i j : Row}
    (hj : rowOK s.large (cell.forms s.indep s.large) j = true)
    (hl : allNonneg (rowPoly s.indep s.large cell i.index).Z = true)
    (hh : allNonneg (neg (rowPoly s.indep s.large cell j.index).Z) = true)
    (h : strictPair (cell.forms s.indep s.large) i j (rowPoly s.indep s.large cell i.index)
      (rowPoly s.indep s.large cell j.index) = true) :
    0 < evalPoly4 (rowPoly s.indep s.large cell i.index).Z x ∨
    0 < evalPoly4 (neg (rowPoly s.indep s.large cell j.index).Z) x := by
  simp only [strictPair, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (strict_left hx h)
  · exact Or.inr (strict_right hx h (fun ht => (row_domain hx hj ht).1))
  · obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.1.trans_ne one_ne_zero)
    have hp := lt_of_le_of_ne (hx.1 k) (Ne.symm hk)
    rcases Bool.or_eq_true_iff.mp (all4_true h k) with a | a
    · exact Or.inl (evalPoly4_pos_of_purePos hl hx.1 hp a)
    · exact Or.inr (evalPoly4_pos_of_purePos hh hx.1 hp a)
  · exact face_strict_sound (Cell.eval_forms hx) hx.1 hl hh h

/-! ## Checked row pairs and positive mixtures -/

/-- A candidate row and the sign/domain tests needed to use it. -/
structure CheckedRow where
  ok : Bool
  row : PolyRow

def pairPoly (indep large : Bool) (cell : Cell) (p : Pair) : CheckedRow :=
  let f := cell.forms indep large
  let get := fun r : Row => rowPoly indep large cell r.index
  let valid := rowOK large f
  match p with
  | .raw j => ⟨valid j, (get j).scale (3 * D_ext)⟩
  | .atZero j =>
    let v := get j
    ⟨valid j && allNonneg (neg v.Z), v.zeroEnd.scale (3 * D_ext)⟩
  | .atThird i =>
    let u := get i
    ⟨valid i && allNonneg u.Z, u.thirdEnd.scale D_ext⟩
  | .eliminate i j =>
    let u := get i
    let v := get j
    let lo := u.Z
    let hi := neg v.Z
    let result := (u.times hi v.deg).plus (v.times lo u.deg)
    ⟨valid i && valid j && allNonneg lo && allNonneg hi &&
      strictPair f i j u v && isZero result.Z, result.scale 3⟩

theorem pairPoly_pos {s : ScalarState} {cell : Cell} {x : Fin 4 → ℝ}
    (hx : cell.represents (pt s) x) (p : Pair)
    (hok : (pairPoly s.indep s.large cell p).ok = true) :
    0 < (pairPoly s.indep s.large cell p).row.eval x s.g s.h s.z := by
  have hD : 0 < ((3 * D_ext : Int) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat]
    exact mul_pos (by norm_num) D_ext_pos
  cases p with
  | raw j =>
    simp only [pairPoly] at hok ⊢
    rw [PolyRow.eval_scale]
    exact mul_pos hD (row_pos hx hok)
  | atZero j =>
    simp only [pairPoly, Bool.and_eq_true] at hok ⊢
    rw [PolyRow.eval_scale, PolyRow.eval_zeroEnd]
    have hz := evalPoly4_nonneg hok.2 hx.1
    rw [evalPoly4_neg, neg_nonneg] at hz
    exact mul_pos hD (Algebra.at_zero (row_pos hx hok.1) hz s.hz_nonneg)
  | atThird i =>
    simp only [pairPoly, Bool.and_eq_true] at hok ⊢
    rw [PolyRow.eval_scale, PolyRow.eval_thirdEnd]
    exact mul_pos D_ext_pos (Algebra.at_third (row_pos hx hok.1)
      (evalPoly4_nonneg hok.2 hx.1) (by linarith [s.hz_le]))
  | eliminate i j =>
    simp only [pairPoly, Bool.and_eq_true] at hok ⊢
    obtain ⟨⟨⟨⟨⟨hi, hj⟩, hlo⟩, hhi⟩, hs⟩, _⟩ := hok
    have hstrict := strictPair_sound hx hj hlo hhi hs
    rw [PolyRow.eval_scale, PolyRow.eval_plus, PolyRow.eval_times, PolyRow.eval_times,
      mul_comm (PolyRow.eval _ _ _ _ _),
      mul_comm (PolyRow.eval _ _ _ _ _)]
    exact mul_pos (by norm_num) (Algebra.strict_elimination (row_pos hx hi) (row_pos hx hj)
      (evalPoly4_nonneg hhi hx.1) (evalPoly4_nonneg hlo hx.1) hstrict.symm)

namespace PolyRow

def raiseBy (N : Poly4) : Nat → PolyRow → PolyRow
  | 0, u => u
  | k + 1, u => raiseBy N k (u.times N 1)

theorem eval_raiseBy (N : Poly4) (k : Nat) (u : PolyRow) (x : Fin 4 → ℝ) (g h z : ℝ) :
    (raiseBy N k u).eval x g h z = u.eval x g h z * evalPoly4 N x ^ k := by
  induction k generalizing u with
  | zero => simp [raiseBy]
  | succ k ih =>
    rw [raiseBy, ih, eval_times, pow_succ]
    ring

def coeffs (u : PolyRow) : Poly4 := u.L ++ u.G ++ u.H ++ u.Z

/-- Divide all four components by one common gcd, preserving the affine row. -/
def primitive (u : PolyRow) : PolyRow :=
  let k : Int := primitiveScale u.coeffs
  ⟨u.deg, divExact u.L k, divExact u.G k, divExact u.H k, divExact u.Z k⟩

theorem eval_primitive (u : PolyRow) (x : Fin 4 → ℝ) (g h z : ℝ) :
    (primitiveScale u.coeffs : ℝ) * u.primitive.eval x g h z = u.eval x g h z := by
  let k := primitiveScale u.coeffs
  have hk : 0 < k := primitiveScale_pos _
  have he (p : Poly4) (hp : ∀ t ∈ p, t ∈ u.coeffs) :
      (k : ℝ) * evalPoly4 (divExact p k) x = evalPoly4 p x := by
    simpa only [Int.cast_natCast] using
      evalPoly4_divExact p k (by omega) (fun t ht => primitiveScale_dvd _ _ (hp t ht)) x
  have hL := he u.L (by intro t ht; simp [coeffs, ht])
  have hG := he u.G (by intro t ht; simp [coeffs, ht])
  have hH := he u.H (by intro t ht; simp [coeffs, ht])
  have hZ := he u.Z (by intro t ht; simp [coeffs, ht])
  simp only [primitive, eval, eval0]
  linear_combination hL + g * hG + h * hH + z * hZ

theorem primitive_pos {u : PolyRow} {x : Fin 4 → ℝ} {g h z : ℝ}
    (hp : 0 < u.eval x g h z) : 0 < u.primitive.eval x g h z := by
  rw [← eval_primitive u x g h z] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end PolyRow

/-- Integer denominator and numerator of 2^q (16+t)/16. Euclidean
division gives 0 ≤ t < 16 even for negative codes. Common factors will
be removed by the subsequent primitive-row normalization. -/
def weights (code : Int) : Int × Int :=
  let q := code / 16
  let t := code % 16
  (16 * 2 ^ (-q).toNat, (16 + t) * 2 ^ q.toNat)

theorem weights_pos (code : Int) : 0 < ((weights code).1 : ℝ) ∧ 0 < ((weights code).2 : ℝ) := by
  have ht : 0 ≤ code % 16 := Int.emod_nonneg _ (by decide)
  have hn : 0 < (weights code).1 ∧ 0 < (weights code).2 := by
    unfold weights
    dsimp only
    constructor <;> positivity
  exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩

theorem weights_ratio (code : Int) :
    ((weights code).2 : ℝ) / (weights code).1 =
      (2 : ℝ) ^ (code / 16) * (16 + ((code % 16 : Int) : ℝ)) / 16 := by
  have hexp (q : Int) : (2 : ℝ) ^ q = 2 ^ q.toNat / 2 ^ (-q).toNat := by
    have he : q = (q.toNat : Int) - ((-q).toNat : Int) := by omega
    conv => lhs; rw [he]
    rw [zpow_natCast_sub_natCast₀ (by norm_num)]
  rw [hexp]
  simp only [weights, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat]
  field_simp

def mixRows (N : Poly4) (u v : PolyRow) (code : Int) : PolyRow :=
  let a := PolyRow.raiseBy N (v.deg - u.deg) u
  let b := PolyRow.raiseBy N (u.deg - v.deg) v
  (a.scale (weights code).1).plus (b.scale (weights code).2)

theorem mixRows_pos {N : Poly4} {u v : PolyRow} {x : Fin 4 → ℝ} {g h z : ℝ}
    (hN : 0 < evalPoly4 N x) (hu : 0 < u.eval x g h z) (hv : 0 < v.eval x g h z)
    (code : Int) : 0 < (mixRows N u v code).eval x g h z := by
  simp only [mixRows, PolyRow.eval_plus, PolyRow.eval_scale, PolyRow.eval_raiseBy]
  obtain ⟨ha, hb⟩ := weights_pos code
  exact add_pos (mul_pos ha (mul_pos hu (pow_pos hN _))) (mul_pos hb (mul_pos hv (pow_pos hN _)))

/-! ## Box, tangent and ellipse tests -/

/-- The ellipse coefficients with B equal to half the negative cross coefficient.
K has degree four, the others have degree two. -/
structure EllipsePoly where
  A : Poly4
  B : Poly4
  E : Poly4
  M : Poly4
  K : Poly4

namespace EllipsePoly

def one (f : Forms) : EllipsePoly :=
  let pr := f.P *ₚ f.R
  let A := 4 •ₚ (f.R *ₚ f.R)
  ⟨A, 2 •ₚ pr, f.P *ₚ (f.P +ₚ f.R), 4 •ₚ pr, A *ₚ pr⟩

def half (f : Forms) : EllipsePoly :=
  let pr := f.P *ₚ f.R
  let rr := f.R *ₚ f.R
  let A := 36 •ₚ rr
  ⟨A, 12 •ₚ pr, 4 •ₚ (f.P *ₚ f.P) +ₚ 8 •ₚ pr, 24 •ₚ pr -ₚ rr, 8 •ₚ (A *ₚ pr)⟩

def check (q : EllipsePoly) (tangent : Bool) (G H t : Poly4) : Bool :=
  let line := q.E *ₚ G -ₚ q.M *ₚ H
  if tangent then allNonneg (neg line)
  else
    -- B-M = F₀-B for M = 2B-F₀.
    let md := q.E *ₚ (q.B -ₚ q.M) *ₚ G -ₚ (q.A *ₚ q.E -ₚ q.B *ₚ q.M) *ₚ H
    let prod := q.K *ₚ t
    allNonneg (2 •ₚ prod -ₚ md) &&
      allNonneg (4 •ₚ ((prod -ₚ md) *ₚ t) -ₚ line *ₚ line)

structure Valid (q : EllipsePoly) (x : Fin 4 → ℝ) (s : ScalarState) : Prop where
  Epos : 0 < evalPoly4 q.E x
  Kpos : 0 < evalPoly4 q.K x
  det : evalPoly4 q.K x = Algebra.det (evalPoly4 q.A x) (evalPoly4 q.B x) (evalPoly4 q.E x)
  ellipse : Algebra.ellipse (evalPoly4 q.A x) (evalPoly4 q.B x) (evalPoly4 q.E x)
    (evalPoly4 q.M x) s.g (1 - s.h) ≤ 0

variable {f : Forms} {x : Fin 4 → ℝ} {s : ScalarState} {n : ℝ}

private theorem sides_pos (hf : f.Eval s x n) :
    0 < evalPoly4 f.P x ∧ 0 < evalPoly4 f.R x := by
  rw [hf.P, hf.R]
  cases s.indep <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> first | exact mul_pos hf.pos s.ha_pos | exact mul_pos hf.pos s.hb_pos

theorem one_valid (hf : f.Eval s x n) : (one f).Valid x s := by
  obtain ⟨hp, hr⟩ := sides_pos hf
  constructor <;>
    simp only [one, evalPoly4_add, evalPoly4_mul, evalPoly4_scale, Int.cast_ofNat]
  · positivity
  · positivity
  · unfold Algebra.det
    ring
  · rw [hf.P, hf.R]
    refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg n) s.hellipse1)
    unfold Algebra.ellipse Algebra.quad ellipseQ1
    ring

theorem half_valid (hf : f.Eval s x n) : (half f).Valid x s := by
  obtain ⟨hp, hr⟩ := sides_pos hf
  constructor <;>
    simp only [half, evalPoly4_add, evalPoly4_sub, evalPoly4_mul, evalPoly4_scale, Int.cast_ofNat]
  · positivity
  · positivity
  · unfold Algebra.det
    ring
  · rw [hf.P, hf.R]
    refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg n) s.hellipseHalf)
    unfold Algebra.ellipse Algebra.quad ellipseQHalf
    ring

theorem check_sound {q : EllipsePoly} (hv : q.Valid x s) (hx : ∀ i, 0 ≤ x i)
    {G H t : Poly4} (hH : 0 ≤ evalPoly4 H x) (ht : 0 ≤ evalPoly4 t x) {tangent : Bool}
    (hc : q.check tangent G H t = true) :
    evalPoly4 G x * s.g - evalPoly4 H x * (1 - s.h) ≤ evalPoly4 t x := by
  have hK := hv.Kpos
  rw [hv.det] at hK
  unfold check at hc
  dsimp only at hc
  split at hc
  · have hl := evalPoly4_nonneg hc hx
    rw [evalPoly4_neg, neg_nonneg, evalPoly4_sub, evalPoly4_mul, evalPoly4_mul] at hl
    exact le_trans (Algebra.tangent_support hv.Epos hK s.hg_nonneg hH hv.ellipse hl) ht
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    have hs := evalPoly4_nonneg h1 hx
    have hd := evalPoly4_nonneg h2 hx
    simp only [evalPoly4_sub, evalPoly4_mul, evalPoly4_scale, Int.cast_ofNat, hv.det] at hs hd
    apply Algebra.ellipse_support hv.Epos hK hv.ellipse
    · unfold Algebra.axis Algebra.md
      linarith only [hs]
    · unfold Algebra.disc Algebra.md Algebra.line
      linarith only [hd]

end EllipsePoly

def PolyRow.corner (u : PolyRow) : Poly4 := neg u.L -ₚ u.H

def supportPoly (f : Forms) (method : Method) (u : PolyRow) : Bool :=
  let t := u.corner
  allNonneg u.G && allNonneg u.H && allNonneg t &&
    match method with
    | .box => allNonneg (4 •ₚ t -ₚ u.G)
    | .tangentOne => (EllipsePoly.one f).check true u.G u.H t
    | .ellipseOne => (EllipsePoly.one f).check false u.G u.H t
    | .tangentHalf => (EllipsePoly.half f).check true u.G u.H t
    | .ellipseHalf => (EllipsePoly.half f).check false u.G u.H t

/-- The checked G and H signs give the lower endpoint. The selected
box, tangent, or discriminant inequality gives the upper endpoint. -/
theorem supportPoly_sound {f : Forms} {x : Fin 4 → ℝ} {s : ScalarState} {n : ℝ}
    (hf : f.Eval s x n) (hx : ∀ i, 0 ≤ x i) {method : Method} {u : PolyRow}
    (hok : supportPoly f method u = true) :
    evalPoly4 u.L x ≤ u.eval0 x s.g s.h ∧ u.eval0 x s.g s.h ≤ 0 := by
  simp only [supportPoly, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hG, hH⟩, ht⟩, hc⟩ := hok
  have g := evalPoly4_nonneg hG hx
  have h := evalPoly4_nonneg hH hx
  have t := evalPoly4_nonneg ht hx
  constructor
  · unfold PolyRow.eval0
    exact le_trans (le_add_of_nonneg_right (mul_nonneg g s.hg_nonneg))
      (le_add_of_nonneg_right (mul_nonneg h s.hh_nonneg))
  have hw : evalPoly4 u.G x * s.g - evalPoly4 u.H x * (1 - s.h) ≤ evalPoly4 u.corner x := by
    cases method with
    | box =>
      have hb := evalPoly4_nonneg hc hx
      rw [evalPoly4_sub, evalPoly4_scale, Int.cast_ofNat, sub_nonneg] at hb
      exact Algebra.box_support (by linarith [s.hg_le]) (sub_nonneg.mpr s.hh_le) g h hb
    | tangentOne => exact EllipsePoly.check_sound (EllipsePoly.one_valid hf) hx h t hc
    | ellipseOne => exact EllipsePoly.check_sound (EllipsePoly.one_valid hf) hx h t hc
    | tangentHalf => exact EllipsePoly.check_sound (EllipsePoly.half_valid hf) hx h t hc
    | ellipseHalf => exact EllipsePoly.check_sound (EllipsePoly.half_valid hf) hx h t hc
  rw [PolyRow.corner, evalPoly4_sub, evalPoly4_neg] at hw
  unfold PolyRow.eval0
  linarith only [hw]

/-! ## Ordinary leaves and interpolation -/

def Pair.isRaw : Pair → Bool
  | .raw _ => true
  | .atZero _ | .atThird _ | .eliminate _ _ => false

/-- A nonzero z coefficient requires a raw input and both endpoint tests. -/
def checkEndpoints (f : Forms) (method : Method) (raw : Bool) (v : PolyRow) : Bool :=
  let u := v.primitive
  decide (0 < polyGcd v.coeffs) &&
    supportPoly f method u && (isZero u.Z || (raw && supportPoly f method u.thirdEnd))

theorem checkEndpoints_sound {f : Forms} {x : Fin 4 → ℝ} {s : ScalarState} {n : ℝ}
    (hf : f.Eval s x n) (hx : ∀ i, 0 ≤ x i) {method : Method} {v : PolyRow} {raw : Bool}
    (hp : 0 < v.eval x s.g s.h s.z) (hc : checkEndpoints f method raw v = true) : False := by
  simp only [checkEndpoints, Bool.and_eq_true, Bool.or_eq_true] at hc
  have h0 := (supportPoly_sound hf hx hc.1.2).2
  have h1 : 3 * v.primitive.eval0 x s.g s.h + evalPoly4 v.primitive.Z x ≤ 0 := by
    rcases hc.2 with hz | ht
    · rw [evalPoly4_eq_zero hz]
      linarith only [h0]
    · rw [← PolyRow.eval0_thirdEnd]
      exact (supportPoly_sound hf hx ht.2).2
  have h := Algebra.interval_endpoints s.hz_nonneg (by linarith [s.hz_le]) h0 h1
  exact (not_lt_of_ge h) (PolyRow.primitive_pos hp)

def checkOrdinary (indep large : Bool) (cell : Cell) (r : Rule) : Bool :=
  let f := cell.forms indep large
  match r with
  | .single method p =>
    let a := pairPoly indep large cell p
    a.ok && checkEndpoints f method p.isRaw a.row
  | .mix method p q code =>
    let a := pairPoly indep large cell p
    let b := pairPoly indep large cell q
    a.ok && b.ok && checkEndpoints f method (p.isRaw || q.isRaw) (mixRows f.N a.row b.row code)

theorem checkOrdinary_sound (s : ScalarState) (cell : Cell) (r : Rule)
    (hc : cell.covers (pt s)) (hh : checkOrdinary s.indep s.large cell r = true) : False := by
  obtain ⟨x, hx⟩ := hc
  have hf := Cell.eval_forms hx
  cases r with
  | single method p =>
    simp only [checkOrdinary, Bool.and_eq_true] at hh
    exact checkEndpoints_sound hf hx.1 (pairPoly_pos hx p hh.1) hh.2
  | mix method p q code =>
    simp only [checkOrdinary, Bool.and_eq_true] at hh
    have hn : 0 < evalPoly4 (cell.forms s.indep s.large).N x := by rw [hf.N]; exact hf.pos
    exact checkEndpoints_sound hf hx.1
      (mixRows_pos hn (pairPoly_pos hx p hh.1.1) (pairPoly_pos hx q hh.1.2) code) hh.2

/-! ## Vertex checks for the contact box -/

/-- Exact integer check of |v/(2s) - num/den| ≤ 1/512. -/
def inRadius (v : Int) (s : Nat) (r : Ratio) : Bool :=
  let scale := 2 * (s : Int)
  let d := (r.den : Int) * scale
  let gap := 512 * ((r.den : Int) * v - (r.num : Int) * scale)
  decide (-d ≤ gap ∧ gap ≤ d)

def checkContact (cell : Cell) (large : Bool := true) : Bool :=
  large && all4 fun j =>
    inRadius (cell.v j 0) cell.scale boxB &&
    inRadius (cell.v j 1 + cell.v j 2) cell.scale boxC &&
    inRadius (cell.v j 2) cell.scale boxE

private theorem weighted_bounds {x v : Fin 4 → ℝ} {l u : ℝ} (hx : ∀ j, 0 ≤ x j)
    (hs : ∑ j, x j = 1) (hv : ∀ j, l ≤ v j ∧ v j ≤ u) :
    l ≤ ∑ j, v j * x j ∧ ∑ j, v j * x j ≤ u := by
  constructor
  · calc
      l = ∑ j, l * x j := by rw [← Finset.mul_sum, hs, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv j).1 (hx j)
  · calc
      _ ≤ ∑ j, u * x j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv j).2 (hx j)
      _ = u := by rw [← Finset.mul_sum, hs, mul_one]

private theorem inRadius_sound {x : Fin 4 → ℝ} {v : Fin 4 → Int} {s : Nat} {q : ℝ} {r : Ratio}
    (hs : 0 < s) (hx : ∀ j, 0 ≤ x j) (hsum : ∑ j, x j = 1)
    (heq : ∑ j, (v j : ℝ) * x j = 2 * (s : ℝ) * q)
    (hv : ∀ j, inRadius (v j) s r = true) :
    Contact.Bounded (q - (r.num : ℝ) / r.den) (1 / 512) := by
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have h (j : Fin 4) :
      -(r.den : ℝ) * (2 * s) ≤
        512 * ((r.den : ℝ) * v j - r.num * (2 * (s : ℝ))) ∧
      512 * ((r.den : ℝ) * v j - r.num * (2 * (s : ℝ))) ≤ (r.den : ℝ) * (2 * s) := by
    have hh := hv j
    simp only [inRadius, decide_eq_true_eq] at hh
    rw [neg_mul]
    exact_mod_cast hh
  have h' := weighted_bounds hx hsum h
  simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, heq] at h'
  unfold Contact.Bounded
  constructor <;> field_simp <;> apply le_of_mul_le_mul_left _ hs' <;> linarith only [h'.1, h'.2]

theorem contact_bounds {s : ScalarState} {cell : Cell} (hl : s.large = true)
    (hc : cell.covers (pt s)) (hh : checkContact cell = true) :
    Contact.Bounded (s.b - 3949 / 20000) (1 / 512) ∧
    Contact.Bounded (s.c - 2773 / 10000) (1 / 512) ∧
    Contact.Bounded (s.e - 109 / 2500) (1 / 512) := by
  obtain ⟨x, hx, hsum, hp⟩ := hc
  have hd : (cell.scale : ℝ) ≠ 0 := by exact_mod_cast cell.scale_pos.ne'
  have hb := (eq_div_iff hd).mp (hp 0)
  have hy := (eq_div_iff hd).mp (hp 1)
  have he := (eq_div_iff hd).mp (hp 2)
  simp [pt, hl] at hb hy he
  have hv := all4_true (Bool.and_eq_true_iff.mp hh).2
  simp only [Bool.and_eq_true] at hv
  have hb' := inRadius_sound (q := s.b) cell.scale_pos hx hsum
    (v := fun j => cell.v j 0) (by rw [← hb]; ring) (fun j => (hv j).1.1)
  have hc' := inRadius_sound (q := s.c) cell.scale_pos hx hsum
    (v := fun j => cell.v j 1 + cell.v j 2) (by
      simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [← hy, ← he, s.he_eq]
      ring) (fun j => (hv j).1.2)
  have he' := inRadius_sound (q := s.e) cell.scale_pos hx hsum
    (v := fun j => cell.v j 2) (by rw [← he]; ring) (fun j => (hv j).2)
  norm_num [boxB, boxC, boxE] at hb' hc' he'
  exact ⟨hb', hc', he'⟩

namespace ContactBridge
open Contact

noncomputable def U (b : ℝ) : ℝ :=
  (b - 197451142513243723345465815369645610898070 / 10 ^ 42) / 4
noncomputable def V (c : ℝ) : ℝ :=
  (c - 277298619953544423880886836360507026641929 / 10 ^ 42) / 4
noncomputable def W (b c e : ℝ) : ℝ :=
  e - 43599284052849735253003508996913001108163 / 10 ^ 42 + U b - V c

theorem u_bound {b : ℝ} (hb : Bounded (b - 3949 / 20000) (1 / 512)) :
    Bounded (2000 * U b) 1 := by
  unfold Bounded U at *
  constructor <;> linarith

theorem v_bound {c : ℝ} (hc : Bounded (c - 2773 / 10000) (1 / 512)) :
    Bounded (2000 * V c) 1 := by
  unfold Bounded V at *
  constructor <;> linarith

theorem w_bound {b c e : ℝ} (hu : Bounded (2000 * U b) 1) (hv : Bounded (2000 * V c) 1)
    (he : Bounded (e - 109 / 2500) (1 / 512)) :
    Bounded (2000 * W b c e) 6 := by
  unfold Bounded W at *
  constructor <;> linarith

theorem b_eq (b : ℝ) : bCoord (U b) = scale * b := by
  unfold bCoord U scale
  ring

theorem c_eq (c : ℝ) : cCoord (V c) = scale * c := by
  unfold cCoord V scale
  ring

theorem e_eq (b c e : ℝ) : eCoord (U b) (V c) (W b c e) = scale * e := by
  unfold eCoord W scale
  ring

end ContactBridge

/-! ## The three active rows at the certified threshold -/

namespace ContactBridge
open Contact

theorem scale_half : (halfScale : ℝ) = scale / 2 := by
  norm_num [halfScale, scale]

theorem scale_cost : (costScaled : ℝ) = scale ^ 2 * C_cert := by
  norm_num [costScaled, scale, C_cert, C_cert_rat]

theorem theta_eq (s : ScalarState) :
    thetaOne s.indep (scale * s.b) (scale * s.c) s.g (1 - s.h) =
    (scale : ℝ) ^ 2 * ellipseQ1 (if s.indep then s.a else s.b)
      (if s.indep then s.b else s.a) s.g (1 - s.h) := by
  have ha : s.a = 1 - s.b - s.c := by linarith [s.hsum_abc]
  rw [ha]
  cases s.indep <;> simp [thetaOne, ellipseQ1, pSide, rSide, sideA] <;> ring

set_option maxHeartbeats 900000 in
theorem row3_eq (s : ScalarState) :
    scaled3 s.indep (scale * s.b) (scale * s.c) (scale * s.e) s.g (1 - s.h) s.z =
    4 * (scale : ℝ) ^ 3 *
      rowVal s.indep C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z 3 := by
  have ha : s.a = 1 - s.b - s.c := by linarith [s.hsum_abc]
  rw [s.he_eq, ha]
  cases s.indep <;>
    norm_num [rowVal, baseRowVal, rowL, rowU, chi, scaled3, fThree, gThree, zThree,
      cutLeft, cutRight, cutN, cutM, sideA, scale_cost, scale_half] <;> ring

set_option maxHeartbeats 900000 in
theorem row4_eq (s : ScalarState) (hl : s.large = true) :
    scaled4 s.indep (scale * s.b) (scale * s.c) (scale * s.e) s.g (1 - s.h) s.z =
    8 * (scale : ℝ) ^ 4 *
      rowVal s.indep C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z 4 := by
  have ha : s.a = 1 - s.b - s.c := by linarith [s.hsum_abc]
  have hy0 : s.y0 = 0 := by simp [s.hy0_eq, hl]
  rw [s.he_eq, ha, hy0]
  cases s.indep <;>
    norm_num [rowVal, baseRowVal, rowL, rowU, chi, scaled4, fFour, gFour, zFour,
      cutLeft, cutInitial, cutN0, cutM, sideA, scale_cost, scale_half] <;> ring

theorem row13_eq (s : ScalarState) :
    scaled13 s.indep (scale * s.b) (scale * s.c) (scale * s.e) s.g (1 - s.h) s.z =
    12 * (scale : ℝ) ^ 3 *
      rowVal s.indep C_cert s.a s.b s.c s.d s.r s.y s.y0 s.g s.h s.z 13 := by
  have h := row3_eq s
  rw [s.he_eq] at h ⊢
  norm_num [rowVal, rowKappa, scaled3, scaled13, zThirteen] at h ⊢
  linear_combination 3 * h

theorem active (s : ScalarState) (hl : s.large = true) (hc : s.c ≤ 1 / 3) :
    Active s.indep (scale * s.b) (scale * s.c) (scale * s.e) s.g (1 - s.h) s.z := by
  have hS : 0 < (scale : ℝ) := scale_pos
  have h3 := s.hrows 3 (by decide) (by decide) (by decide) (fun _ => by decide) (by omega)
  have h4 := s.hrows 4 (by decide) (by decide) (by decide) (fun _ => by decide) (by omega)
  have h13 := s.hrows 13 (by decide) (by decide) (by decide) (fun _ => by decide) (fun _ => hc)
  unfold Active
  rw [theta_eq s, row3_eq s, row4_eq s hl, row13_eq s]
  exact ⟨s.hg_nonneg, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) s.hellipse1,
    mul_pos (by positivity) h3, mul_pos (by positivity) h4, mul_pos (by positivity) h13⟩

end ContactBridge

open ContactBridge in
theorem checkContact_sound (s : ScalarState) (cell : Cell)
    (hl : s.large = true) (hc : cell.covers (pt s)) (hh : checkContact cell = true) : False := by
  obtain ⟨hb, hct, he⟩ := contact_bounds hl hc hh
  have hu := u_bound hb
  have hv := v_bound hct
  have hw := w_bound hu hv he
  have hthird : s.c ≤ 1 / 3 := by linarith only [hct.2]
  have h := Contact.no_active_point s.indep s.g (1 - s.h) s.z hu hv hw
  rw [b_eq, c_eq, e_eq] at h
  exact h (active s hl hthird)

/-! ## Tree induction -/

def checkTree (indep large : Bool) (cell : Cell) {n : Nat} (t : Tree true n) : Bool :=
  Tree.check (checkOrdinary indep large) (fun c => checkContact c large) Cell.divide t cell

/-- Every accepted tree excludes exactly the scalar states in the indicated
regime whose normalized point lies in its starting cell. -/
theorem checkTree_sound (s : FinalClosure.ScalarState) {n : Nat} (t : Tree true n)
    (cell : Cell) (hcheck : checkTree s.indep s.large cell t = true)
    (hcover : cell.covers (pt s)) : False := by
  refine Tree.sound (checkOrdinary s.indep s.large) (fun c => checkContact c s.large)
    Cell.divide (fun c => c.covers (pt s) → False) ?_ ?_ ?_ t cell hcheck hcover
  · exact fun c r hr hc => checkOrdinary_sound s c r hc hr
  · intro _ c h hc
    have hl : s.large = true := (Bool.and_eq_true_iff.mp h).1
    rw [hl] at h
    exact checkContact_sound s c hl hc h
  · intro c edge left right hc
    exact (Cell.divide_covers edge hc).elim left right

theorem forest_sound {indep large : Bool} {n : Nat} (t : Tree true n)
    (hcheck : checkTree indep large rootCell t = true) :
    ∀ s : FinalClosure.ScalarState, s.indep = indep → s.large = large → False := by
  intro s hi hl
  subst indep large
  exact checkTree_sound s t rootCell hcheck (rootCell_covers s)

#print axioms forest_sound

end Game7.Round5
