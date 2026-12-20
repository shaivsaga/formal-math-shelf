-- Ring identities and ordered-ring support rules for Game 7 Round 5.
-- B denotes half of the negative cross coefficient. K is A*E-B^2.
namespace Game7.Round5.Algebra

open Lean.Grind
variable {R : Type} [CommRing R]

-- Alpha and beta are the missing cross-edge densities on the ordered sides.
def deficit (a b c z alpha beta : R) : R := a*alpha + b*beta - 2*c*z

theorem density_row (a b c z alpha beta internal cost : R) :
    (a+b)*c - 4*cost + internal - c^2*z =
      internal + a*c*(1-alpha) + b*c*(1-beta) + c^2*z - 4*cost +
      c*deficit a b c z alpha beta := by
  unfold deficit
  grind

theorem left_row (m q alpha z inside cost : R) :
    m*q - cost + inside + q^2*z =
      inside + m*q*(1-alpha) + q^2*z - cost + m*q*alpha := by
  grind

theorem right_row (m n b c e alpha beta z h inside cost : R) :
    (n+b)*e - cost + inside + n*b*h + e*(e-2*c)*z =
      inside + n*b*h + (n*(1-alpha)+b*(1-beta))*e + e^2*z - cost
      - m*e*alpha + e*deficit (m+n) b c z alpha beta := by
  unfold deficit
  grind

theorem other_row (a b c r alpha beta z inside cost : R) :
    b*(r*c-cost) + b*inside + c^2*(b-2*r)*z =
      b*(inside+r*c*(1-beta)+c^2*z-cost) - a*r*c*alpha +
      r*c*deficit a b c z alpha beta := by
  unfold deficit
  grind

theorem cancel_row3 (x v m e y alpha delta : R) :
    e*(x+m*y*alpha) + y*(v-m*e*alpha+e*delta) =
      e*x + y*v + e*y*delta := by
  grind

theorem cancel_rows4_to_8 (x v l t k alpha delta : R) :
    t*(x+l*alpha) + l*(v-t*alpha+k*delta) = t*x + l*v + l*k*delta := by
  grind

theorem bound_row9 (v m e alpha delta : R) :
    v-m*e*alpha+e*delta+m*e = v+m*e*(1-alpha)+e*delta := by
  grind

theorem triangle_update (x d k threshold z : R) :
    x+k*d+k*threshold-4*k*threshold*z =
      x+k*(d-threshold*(4*z-1)) := by
  grind

theorem triangle_square (z : R) :
    4*z*(4*z-1)-(4*z-1) = (4*z-1)^2 := by
  grind

theorem eliminate_z (x y p q z : R) :
    (-q)*(x+p*z)+p*(y+q*z) = (-q)*x+p*y := by
  grind

theorem interpolate_z (x y z : R) :
    (1-3*z)*x + z*(3*x+y) = x+y*z := by
  grind

def quad (A B E x y : R) : R := A*x^2-2*B*x*y+E*y^2
def det (A B E : R) : R := A*E-B^2
def ellipse (A B E M g k : R) : R := quad A B E g k + M*g-E*k
def line (E M G H : R) : R := E*G-M*H
def md (A B E M G H : R) : R := E*(B-M)*G-(A*E-B*M)*H
def axis (K d t : R) : R := 2*K*t-d
def disc (K d l t : R) : R := 4*(K*t-d)*t-l^2

theorem theta_one (p r g h : R) :
    let t := p*r*h
    let s := r^2*g
    p*r^2 * ellipse (4*r^2) (2*p*r) (p*(p+r)) (4*p*r) g (1-h) =
      r*t^2+p*(t+2*s)^2-p*r*(r+p)*t := by
  unfold ellipse quad
  grind

theorem theta_half (p r g h : R) :
    let t := p*r*h
    let s := r^2*g
    p*r^2 * ellipse (36*r^2) (12*p*r) (4*p^2+8*p*r) (24*p*r-r^2) g (1-h) =
      8*r*t^2+4*p*(t+2*s)*(t+4*s)-p*(r^2*s-4*s^2)-4*p*r*(2*r+p)*t := by
  unfold ellipse quad
  grind

theorem det_one (p r : R) :
    det (4*r^2) (2*p*r) (p*(p+r)) = 4*p*r^3 := by
  unfold det
  grind

theorem det_half (p r : R) :
    det (36*r^2) (12*p*r) (4*p^2+8*p*r) = 288*p*r^3 := by
  unfold det
  grind

theorem variance_square (theta x y : R) :
    4*theta*(x+y)*(theta*x+y) =
      (2*theta*x+(1+theta)*y)^2 - (1-theta)^2*y^2 := by
  grind

theorem quad_square (A B E x y : R) :
    E * quad A B E x y = (E*y-B*x)^2 + det A B E*x^2 := by
  unfold quad det
  grind

def cross (A B E M g k G H : R) : R :=
  G*(2*E*k-2*B*g-E)+H*(2*A*g-2*B*k+M)

theorem support_identity (A B E M g k G H t : R) :
    let K := det A B E
    let d := md A B E M G H
    let w := G*g-H*k
    (axis K d t)^2 - (axis K d w)^2 =
      K*disc K d (line E M G H) t +
      K*(cross A B E M g k G H)^2 -
      4*K*ellipse A B E M g k*quad A B E H G := by
  unfold det md line disc axis ellipse quad cross
  grind

section Ordered
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem unscale {c x y : R} (hc : 0 < c) (h : c*x ≤ c*y) : x ≤ y := by
  apply LinearOrder.le_of_not_lt
  intro hxy
  exact Preorder.not_ge_of_lt (OrderedRing.mul_lt_mul_of_pos_left hxy hc) h

theorem squares {x y : R} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  apply LinearOrder.le_of_not_lt
  intro bad
  have diff : 0 < x-y := by grind
  have sum : 0 < x+y := by grind
  have pos := OrderedRing.mul_pos diff sum
  have id : (x-y)*(x+y) = x^2-y^2 := by grind
  rw [id] at pos
  grind

theorem quad_nonneg {A B E : R} (hE : 0 < E) (hK : 0 < det A B E)
    (x y : R) : 0 ≤ quad A B E x y := by
  apply unscale hE
  rw [Semiring.mul_zero, quad_square]
  have left := OrderedRing.sq_nonneg (a := E*y-B*x)
  have right := OrderedRing.mul_nonneg (Preorder.le_of_lt hK) (OrderedRing.sq_nonneg (a := x))
  grind

theorem tangent_support {A B E M g k G H : R}
    (hE : 0 < E) (hK : 0 < det A B E)
    (hg : 0 ≤ g) (hH : 0 ≤ H)
    (hQ : ellipse A B E M g k ≤ 0) (hl : line E M G H ≤ 0) :
    G*g-H*k ≤ 0 := by
  have hn := quad_nonneg hE hK g k
  unfold ellipse at hQ
  have h0 : 0 ≤ E*k-M*g := by grind
  have h1 := OrderedRing.mul_nonneg hH h0
  have h2 := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hl hg
  have id : E*(G*g-H*k) = line E M G H*g-H*(E*k-M*g) := by
    unfold line
    grind
  apply unscale hE
  rw [id, Semiring.mul_zero]
  grind

theorem box_support {g k G H t : R}
    (hg : 4*g ≤ 1) (hk : 0 ≤ k) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hc : G ≤ 4*t) : G*g-H*k ≤ t := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hg hG
  have h2 := OrderedRing.mul_nonneg hH hk
  have id : G*(4*g) = 4*(G*g) := by grind
  rw [id, Semiring.mul_one] at h1
  grind

theorem ellipse_support {A B E M g k G H t : R}
    (hE : 0 < E) (hK : 0 < det A B E) (hQ : ellipse A B E M g k ≤ 0)
    (hSign : 0 ≤ axis (det A B E) (md A B E M G H) t)
    (hDisc : 0 ≤ disc (det A B E) (md A B E M G H) (line E M G H) t) :
    G*g-H*k ≤ t := by
  have h0 := Preorder.le_of_lt hK
  have h1 := OrderedRing.mul_nonneg h0 hDisc
  have h2 := OrderedRing.mul_nonneg h0 (OrderedRing.sq_nonneg (a := cross A B E M g k G H))
  have h3 := OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg (R := R) 4) h0
  have h4 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos h3 hQ
  have h5 := OrderedRing.mul_nonpos_of_nonpos_of_nonneg h4 (quad_nonneg hE hK H G)
  have hs : (axis (det A B E) (md A B E M G H) (G*g-H*k))^2 ≤
      (axis (det A B E) (md A B E M G H) t)^2 := by
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [support_identity]
    grind
  have result := squares hSign hs
  unfold axis at result
  apply unscale hK
  have rearrange (x : R) : 2 * det A B E * x = 2 * (det A B E * x) := by grind
  rw [rearrange, rearrange] at result
  grind

theorem strict_elimination {x y u v : R}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (strict : 0 < u ∨ 0 < v) : 0 < u*x+v*y := by
  cases strict with
  | inl a =>
      have p := OrderedRing.mul_pos a hx
      have q := OrderedRing.mul_nonneg hv (Preorder.le_of_lt hy)
      grind
  | inr a =>
      have p := OrderedRing.mul_nonneg hu (Preorder.le_of_lt hx)
      have q := OrderedRing.mul_pos a hy
      grind

theorem triangle_linear {c z tau delta : R} (hc : 0 < c) (h3 : 3*c ≤ 1)
    (hl : c^3*z*(4*z-1) ≤ 3*tau) (hu : 4*(1-3*c)*tau ≤ c^3*delta) :
    (1-3*c)*(4*z-1) ≤ 3*delta := by
  have hc3 : 0 < c^3 := by
    have aux := OrderedRing.mul_pos (OrderedRing.mul_pos hc hc) hc
    grind
  have h0 : 0 ≤ 1-3*c := by grind
  have low := OrderedRing.mul_le_mul_of_nonneg_left hl h0
  have sq := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (Preorder.le_of_lt hc3) h0)
    (OrderedRing.sq_nonneg (a := 4*z-1))
  apply unscale hc3
  grind

theorem interval_endpoints {x y z : R} (hz : 0 ≤ z) (h3 : 3*z ≤ 1)
    (h0 : x ≤ 0) (h1 : 3*x+y ≤ 0) : x+y*z ≤ 0 := by
  have h := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-3*z by grind) h0
  have k := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hz h1
  rw [← interpolate_z]
  grind

theorem at_zero {x y z : R} (hx : x+y*z > 0)
    (hy : y ≤ 0) (hz : 0 ≤ z) : 0 < x := by
  have h := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hy hz
  grind

theorem at_third {x y z : R} (hx : x+y*z > 0)
    (hy : 0 ≤ y) (hz : 3*z ≤ 1) : 0 < 3*x+y := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left hz hy
  grind

-- For p = 1 or p = 2 this is the midpoint or two-thirds split.
-- The second branch multiplies every untouched coordinate by p. All
-- polynomials used for a child have homogeneous degree, so this is harmless.
theorem split_coverage {p x y : R} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ u v : R, 0 ≤ u ∧ 0 ≤ v ∧ u+v=x+y ∧
      ∀ a b w : R, (1+p)*w = a+p*b → u*w+v*b = x*a+y*b) ∨
    (∃ u v : R, 0 ≤ u ∧ 0 ≤ v ∧ u+v=p*(x+y) ∧
      ∀ a b w : R, (1+p)*w = a+p*b → u*a+v*w = p*(x*a+y*b)) := by
  have ph : 0 ≤ 1+p := by grind
  cases Std.le_total (a := p*x) (b := y) with
  | inl h =>
      left
      refine ⟨(1+p)*x, y-p*x, OrderedRing.mul_nonneg ph hx,
        OrderedAdd.sub_nonneg_iff.mpr h, by grind, ?_⟩
      intro a b w eq
      have h0 := congrArg (fun s => x*s) eq
      grind
  | inr h =>
      right
      refine ⟨p*x-y, (1+p)*y, OrderedAdd.sub_nonneg_iff.mpr h,
        OrderedRing.mul_nonneg ph hy, by grind, ?_⟩
      intro a b w eq
      have h0 := congrArg (fun s => y*s) eq
      grind

theorem nonnegative_power {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero =>
      rw [Semiring.pow_zero]
      exact Preorder.le_of_lt OrderedRing.zero_lt_one
  | succ n ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_nonneg ih hx

omit [Std.LawfulOrderLT R] in
theorem positive_power {x : R} (hx : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero =>
      rw [Semiring.pow_zero]
      exact OrderedRing.zero_lt_one
  | succ n ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_pos ih hx

structure Term where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  coeff : R

def Term.eval (t : Term (R := R)) (u v w x : R) : R :=
  t.coeff * u^t.a * v^t.b * w^t.c * x^t.d

def poly (ts : List (Term (R := R))) (u v w x : R) : R :=
  ts.foldr (fun t total => t.eval u v w x + total) 0

theorem coeff_nonneg {ts : List (Term (R := R))} {u v w x : R}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (h : ∀ t ∈ ts, 0 ≤ t.coeff) : 0 ≤ poly ts u v w x := by
  induction ts with
  | nil =>
      unfold poly
      exact Std.le_refl _
  | cons t ts ih =>
      have ht := h t (List.mem_cons_self ..)
      have hr := ih (fun q a => h q (List.mem_cons_of_mem t a))
      have val : 0 ≤ t.eval u v w x :=
        OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
          (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht
          (nonnegative_power hu t.a)) (nonnegative_power hv t.b))
          (nonnegative_power hw t.c)) (nonnegative_power hx t.d)
      unfold poly at hr ⊢
      rw [List.foldr_cons]
      grind

end Ordered
end Game7.Round5.Algebra
