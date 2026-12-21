import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.FixedPoints
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 90000000
set_option maxRecDepth 4096

namespace Arxiv.«2603.22010»
noncomputable def tourSum (k : ℕ) {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i : Fin n, (√(∑ j, (x i j - x (finRotate n i) j) ^ 2)) ^ k

namespace FrameSix

/-!
## Cyclic six-dimensional FrameSix traversal

In the centered cube [-1,1]⁶, a child satisfies 2u = offset + perm(v).
Lowercase letters indicate positive axes and uppercase letters negative axes.
The cyclic top rule is used once, then the ordinary recursive rule repeats.
The child table records each clock reversal.
-/
inductive A where
  | x | y | z | w | h | k | X | Y | Z | W | H | K
  deriving DecidableEq
open A
structure V (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α
  deriving DecidableEq

def neg : A → A
  | x => X | y => Y | z => Z | w => W | h => H | k => K | X => x | Y => y | Z => z | W => w | H => h | K => k

def act {α : Type} (f : α → α) (v : V α) : A → α
  | x => v.a | y => v.b | z => v.c | w => v.d | h => v.e | k => v.f | X => f v.a | Y => f v.b | Z => f v.c | W => f v.d | H => f v.e | K => f v.f

structure Child where
  off : V ℤ
  perm : V A
  rev : Bool

def rule (top : Bool) (i : Fin 64) : Child :=
  match i.val with
  | 0 => if top then ⟨⟨-1,-1,-1,-1,-1,-1⟩,⟨X,y,z,w,H,K⟩,false⟩ else ⟨⟨-1,-1,-1,-1,-1,-1⟩,⟨k,h,z,w,y,x⟩,false⟩
  | 1 => if top then ⟨⟨-1,-1,-1,-1,-1,1⟩,⟨w,h,z,y,K,X⟩,true⟩ else ⟨⟨-1,-1,-1,-1,-1,1⟩,⟨k,w,h,z,x,y⟩,false⟩
  | 2 => if top then ⟨⟨-1,-1,-1,-1,1,1⟩,⟨k,h,z,w,y,X⟩,false⟩ else ⟨⟨-1,-1,-1,-1,1,1⟩,⟨k,z,w,X,y,h⟩,true⟩
  | 3 => if top then ⟨⟨-1,-1,-1,-1,1,-1⟩,⟨k,w,h,x,z,Y⟩,false⟩ else ⟨⟨-1,-1,-1,-1,1,-1⟩,⟨h,z,k,Y,w,x⟩,true⟩
  | 4 => if top then ⟨⟨-1,-1,-1,1,1,-1⟩,⟨X,h,k,y,w,Z⟩,true⟩ else ⟨⟨-1,-1,-1,1,1,-1⟩,⟨z,y,k,h,w,x⟩,false⟩
  | 5 => if top then ⟨⟨-1,-1,-1,1,1,1⟩,⟨Y,w,k,h,z,x⟩,false⟩ else ⟨⟨-1,-1,-1,1,1,1⟩,⟨k,y,x,h,w,z⟩,false⟩
  | 6 => if top then ⟨⟨-1,-1,-1,1,-1,1⟩,⟨W,k,h,y,Z,X⟩,false⟩ else ⟨⟨-1,-1,-1,1,-1,1⟩,⟨k,y,W,h,x,z⟩,true⟩
  | 7 => if top then ⟨⟨-1,-1,-1,1,-1,-1⟩,⟨W,h,x,k,Y,Z⟩,false⟩ else ⟨⟨-1,-1,-1,1,-1,-1⟩,⟨h,w,Z,k,y,x⟩,true⟩
  | 8 => if top then ⟨⟨-1,-1,1,1,-1,-1⟩,⟨H,k,y,X,Z,W⟩,true⟩ else ⟨⟨-1,-1,1,1,-1,-1⟩,⟨k,h,z,w,y,x⟩,false⟩
  | 9 => if top then ⟨⟨-1,-1,1,1,-1,1⟩,⟨W,h,y,X,K,z⟩,false⟩ else ⟨⟨-1,-1,1,1,-1,1⟩,⟨z,h,k,y,x,w⟩,false⟩
  | 10 => if top then ⟨⟨-1,-1,1,1,1,1⟩,⟨H,k,y,w,x,z⟩,false⟩ else ⟨⟨-1,-1,1,1,1,1⟩,⟨y,X,k,w,h,z⟩,true⟩
  | 11 => if top then ⟨⟨-1,-1,1,1,1,-1⟩,⟨W,h,z,y,K,x⟩,true⟩ else ⟨⟨-1,-1,1,1,1,-1⟩,⟨h,Y,w,z,k,x⟩,true⟩
  | 12 => if top then ⟨⟨-1,-1,1,-1,1,-1⟩,⟨Y,h,z,K,W,x⟩,false⟩ else ⟨⟨-1,-1,1,-1,1,-1⟩,⟨h,Y,w,Z,k,x⟩,false⟩
  | 13 => if top then ⟨⟨-1,-1,1,-1,1,1⟩,⟨Z,w,h,K,X,y⟩,false⟩ else ⟨⟨-1,-1,1,-1,1,1⟩,⟨w,Y,h,X,k,z⟩,false⟩
  | 14 => if top then ⟨⟨-1,-1,1,-1,-1,1⟩,⟨W,h,k,x,Y,z⟩,true⟩ else ⟨⟨-1,-1,1,-1,-1,1⟩,⟨h,Y,k,w,X,z⟩,false⟩
  | 15 => if top then ⟨⟨-1,-1,1,-1,-1,-1⟩,⟨H,x,k,y,Z,W⟩,false⟩ else ⟨⟨-1,-1,1,-1,-1,-1⟩,⟨w,Z,h,y,k,x⟩,true⟩
  | 16 => if top then ⟨⟨-1,1,1,-1,-1,-1⟩,⟨K,y,X,z,W,H⟩,true⟩ else ⟨⟨-1,1,1,-1,-1,-1⟩,⟨k,w,z,y,h,x⟩,false⟩
  | 17 => if top then ⟨⟨-1,1,1,-1,-1,1⟩,⟨K,y,W,h,Z,x⟩,false⟩ else ⟨⟨-1,1,1,-1,-1,1⟩,⟨y,h,z,w,x,k⟩,false⟩
  | 18 => if top then ⟨⟨-1,1,1,-1,1,1⟩,⟨H,w,K,y,z,X⟩,false⟩ else ⟨⟨-1,1,1,-1,1,1⟩,⟨z,h,k,X,y,w⟩,true⟩
  | 19 => if top then ⟨⟨-1,1,1,-1,1,-1⟩,⟨K,y,H,x,w,Z⟩,false⟩ else ⟨⟨-1,1,1,-1,1,-1⟩,⟨z,h,w,K,y,x⟩,true⟩
  | 20 => if top then ⟨⟨-1,1,1,1,1,-1⟩,⟨x,z,K,y,h,W⟩,true⟩ else ⟨⟨-1,1,1,1,1,-1⟩,⟨z,k,h,y,w,x⟩,false⟩
  | 21 => if top then ⟨⟨-1,1,1,1,1,1⟩,⟨x,k,H,y,w,z⟩,false⟩ else ⟨⟨-1,1,1,1,1,1⟩,⟨X,w,k,h,z,y⟩,true⟩
  | 22 => if top then ⟨⟨-1,1,1,1,-1,1⟩,⟨K,z,H,y,x,w⟩,true⟩ else ⟨⟨-1,1,1,1,-1,1⟩,⟨H,y,z,w,X,k⟩,false⟩
  | 23 => if top then ⟨⟨-1,1,1,1,-1,-1⟩,⟨H,k,X,w,y,Z⟩,false⟩ else ⟨⟨-1,1,1,1,-1,-1⟩,⟨K,h,z,y,w,x⟩,true⟩
  | 24 => if top then ⟨⟨-1,1,-1,1,-1,-1⟩,⟨K,X,Y,h,z,W⟩,true⟩ else ⟨⟨-1,1,-1,1,-1,-1⟩,⟨W,h,K,z,y,x⟩,false⟩
  | 25 => if top then ⟨⟨-1,1,-1,1,-1,1⟩,⟨K,Y,W,h,x,z⟩,false⟩ else ⟨⟨-1,1,-1,1,-1,1⟩,⟨H,z,Y,w,x,k⟩,false⟩
  | 26 => if top then ⟨⟨-1,1,-1,1,1,1⟩,⟨x,Z,H,k,y,w⟩,true⟩ else ⟨⟨-1,1,-1,1,1,1⟩,⟨Z,w,X,h,k,y⟩,false⟩
  | 27 => if top then ⟨⟨-1,1,-1,1,1,-1⟩,⟨x,K,W,h,y,Z⟩,false⟩ else ⟨⟨-1,1,-1,1,1,-1⟩,⟨Y,z,k,w,h,x⟩,true⟩
  | 28 => if top then ⟨⟨-1,1,-1,-1,1,-1⟩,⟨Z,K,H,X,y,W⟩,false⟩ else ⟨⟨-1,1,-1,-1,1,-1⟩,⟨Y,w,k,Z,h,x⟩,false⟩
  | 29 => if top then ⟨⟨-1,1,-1,-1,1,1⟩,⟨W,Z,H,k,y,X⟩,true⟩ else ⟨⟨-1,1,-1,-1,1,1⟩,⟨K,y,h,X,w,z⟩,false⟩
  | 30 => if top then ⟨⟨-1,1,-1,-1,-1,1⟩,⟨Y,Z,H,w,K,X⟩,false⟩ else ⟨⟨-1,1,-1,-1,-1,1⟩,⟨Y,w,h,k,x,z⟩,true⟩
  | 31 => if top then ⟨⟨-1,1,-1,-1,-1,-1⟩,⟨Z,W,K,h,x,Y⟩,true⟩ else ⟨⟨-1,1,-1,-1,-1,-1⟩,⟨Z,k,y,h,w,x⟩,true⟩
  | 32 => if top then ⟨⟨1,1,-1,-1,-1,-1⟩,⟨z,Y,W,k,X,H⟩,true⟩ else ⟨⟨1,1,-1,-1,-1,-1⟩,⟨y,w,h,k,z,X⟩,true⟩
  | 33 => if top then ⟨⟨1,1,-1,-1,-1,1⟩,⟨z,W,H,k,Y,x⟩,false⟩ else ⟨⟨1,1,-1,-1,-1,1⟩,⟨y,w,h,k,x,z⟩,false⟩
  | 34 => if top then ⟨⟨1,1,-1,-1,1,1⟩,⟨w,K,Y,h,z,X⟩,false⟩ else ⟨⟨1,1,-1,-1,1,1⟩,⟨y,h,k,X,w,z⟩,true⟩
  | 35 => if top then ⟨⟨1,1,-1,-1,1,-1⟩,⟨w,H,K,x,y,Z⟩,false⟩ else ⟨⟨1,1,-1,-1,1,-1⟩,⟨y,h,w,Z,k,x⟩,true⟩
  | 36 => if top then ⟨⟨1,1,-1,1,1,-1⟩,⟨h,K,x,y,z,W⟩,true⟩ else ⟨⟨1,1,-1,1,1,-1⟩,⟨h,k,y,z,w,X⟩,true⟩
  | 37 => if top then ⟨⟨1,1,-1,1,1,1⟩,⟨w,H,x,y,k,z⟩,false⟩ else ⟨⟨1,1,-1,1,1,1⟩,⟨y,k,x,z,w,h⟩,false⟩
  | 38 => if top then ⟨⟨1,1,-1,1,-1,1⟩,⟨h,K,W,y,X,z⟩,false⟩ else ⟨⟨1,1,-1,1,-1,1⟩,⟨k,h,Z,y,x,w⟩,true⟩
  | 39 => if top then ⟨⟨1,1,-1,1,-1,-1⟩,⟨w,H,Y,z,k,x⟩,true⟩ else ⟨⟨1,1,-1,1,-1,-1⟩,⟨h,w,Z,k,y,x⟩,true⟩
  | 40 => if top then ⟨⟨1,1,1,1,-1,-1⟩,⟨y,H,k,z,w,x⟩,false⟩ else ⟨⟨1,1,1,1,-1,-1⟩,⟨k,z,y,h,w,x⟩,false⟩
  | 41 => if top then ⟨⟨1,1,1,1,-1,1⟩,⟨z,W,k,h,x,y⟩,false⟩ else ⟨⟨1,1,1,1,-1,1⟩,⟨h,w,z,y,x,k⟩,false⟩
  | 42 => if top then ⟨⟨1,1,1,1,1,1⟩,⟨w,H,X,k,y,z⟩,true⟩ else ⟨⟨1,1,1,1,1,1⟩,⟨X,k,z,y,w,h⟩,true⟩
  | 43 => if top then ⟨⟨1,1,1,1,1,-1⟩,⟨h,K,Y,z,w,X⟩,false⟩ else ⟨⟨1,1,1,1,1,-1⟩,⟨Z,w,y,k,h,x⟩,true⟩
  | 44 => if top then ⟨⟨1,1,1,-1,1,-1⟩,⟨y,H,W,Z,k,x⟩,false⟩ else ⟨⟨1,1,1,-1,1,-1⟩,⟨W,k,z,Y,h,x⟩,false⟩
  | 45 => if top then ⟨⟨1,1,1,-1,1,1⟩,⟨z,W,X,H,k,y⟩,false⟩ else ⟨⟨1,1,1,-1,1,1⟩,⟨H,y,z,X,k,w⟩,false⟩
  | 46 => if top then ⟨⟨1,1,1,-1,-1,1⟩,⟨z,Y,w,K,x,h⟩,true⟩ else ⟨⟨1,1,1,-1,-1,1⟩,⟨H,w,k,y,x,z⟩,true⟩
  | 47 => if top then ⟨⟨1,1,1,-1,-1,-1⟩,⟨w,X,h,K,y,Z⟩,false⟩ else ⟨⟨1,1,1,-1,-1,-1⟩,⟨K,z,h,w,y,x⟩,true⟩
  | 48 => if top then ⟨⟨1,-1,1,-1,-1,-1⟩,⟨h,Y,k,x,z,W⟩,true⟩ else ⟨⟨1,-1,1,-1,-1,-1⟩,⟨H,W,z,y,k,x⟩,false⟩
  | 49 => if top then ⟨⟨1,-1,1,-1,-1,1⟩,⟨h,W,k,y,x,z⟩,false⟩ else ⟨⟨1,-1,1,-1,-1,1⟩,⟨H,W,k,y,x,z⟩,false⟩
  | 50 => if top then ⟨⟨1,-1,1,-1,1,1⟩,⟨k,H,X,z,y,w⟩,true⟩ else ⟨⟨1,-1,1,-1,1,1⟩,⟨K,Y,w,X,h,z⟩,true⟩
  | 51 => if top then ⟨⟨1,-1,1,-1,1,-1⟩,⟨k,H,Y,x,w,Z⟩,false⟩ else ⟨⟨1,-1,1,-1,1,-1⟩,⟨Y,Z,k,W,h,x⟩,true⟩
  | 52 => if top then ⟨⟨1,-1,1,1,1,-1⟩,⟨X,K,Z,y,h,W⟩,true⟩ else ⟨⟨1,-1,1,1,1,-1⟩,⟨W,H,y,z,k,x⟩,false⟩
  | 53 => if top then ⟨⟨1,-1,1,1,1,1⟩,⟨X,H,K,y,w,z⟩,false⟩ else ⟨⟨1,-1,1,1,1,1⟩,⟨W,X,k,y,h,z⟩,false⟩
  | 54 => if top then ⟨⟨1,-1,1,1,-1,1⟩,⟨k,H,Z,y,x,w⟩,true⟩ else ⟨⟨1,-1,1,1,-1,1⟩,⟨H,z,k,y,X,w⟩,false⟩
  | 55 => if top then ⟨⟨1,-1,1,1,-1,-1⟩,⟨k,H,X,w,y,Z⟩,false⟩ else ⟨⟨1,-1,1,1,-1,-1⟩,⟨H,w,z,y,k,x⟩,true⟩
  | 56 => if top then ⟨⟨1,-1,-1,1,-1,-1⟩,⟨X,K,Y,h,z,W⟩,true⟩ else ⟨⟨1,-1,-1,1,-1,-1⟩,⟨W,y,Z,h,k,x⟩,false⟩
  | 57 => if top then ⟨⟨1,-1,-1,1,-1,1⟩,⟨Y,K,W,h,x,z⟩,false⟩ else ⟨⟨1,-1,-1,1,-1,1⟩,⟨Z,h,Y,k,x,w⟩,false⟩
  | 58 => if top then ⟨⟨1,-1,-1,1,1,1⟩,⟨Z,x,H,k,y,w⟩,true⟩ else ⟨⟨1,-1,-1,1,1,1⟩,⟨H,k,x,w,y,z⟩,true⟩
  | 59 => if top then ⟨⟨1,-1,-1,1,1,-1⟩,⟨X,y,H,k,w,Z⟩,false⟩ else ⟨⟨1,-1,-1,1,1,-1⟩,⟨H,w,y,z,k,x⟩,true⟩
  | 60 => if top then ⟨⟨1,-1,-1,-1,1,-1⟩,⟨w,h,K,x,y,Z⟩,true⟩ else ⟨⟨1,-1,-1,-1,1,-1⟩,⟨W,k,y,Z,h,x⟩,false⟩
  | 61 => if top then ⟨⟨1,-1,-1,-1,1,1⟩,⟨z,k,H,y,w,X⟩,true⟩ else ⟨⟨1,-1,-1,-1,1,1⟩,⟨W,k,z,x,y,h⟩,true⟩
  | 62 => if top then ⟨⟨1,-1,-1,-1,-1,1⟩,⟨k,h,W,y,Z,X⟩,false⟩ else ⟨⟨1,-1,-1,-1,-1,1⟩,⟨H,k,y,w,x,z⟩,true⟩
  | _ => if top then ⟨⟨1,-1,-1,-1,-1,-1⟩,⟨h,y,X,z,W,K⟩,false⟩ else ⟨⟨1,-1,-1,-1,-1,-1⟩,⟨Z,h,k,w,y,x⟩,true⟩

def digit (r : Bool) (i : Fin 64) : ℕ := if r then 63 - i.val else i.val
def nextRev (r : Bool) (u : Child) := r ^^ u.rev

/-- One component of a displacement d + right(v) − left(u).
The integer d is measured in half cell widths. -/
structure Row where
  d : ℤ
  l : A
  r : A
  deriving DecidableEq
/-- A signed time gap, two reversal flags and the six spatial rows. -/
structure S where
  g : ℤ
  l : Bool
  r : Bool
  a : Row
  b : Row
  c : Row
  d : Row
  e : Row
  f : Row
  deriving DecidableEq

def Row.down (w : Row) (u v : Child) : Row :=
  ⟨2*w.d + act Neg.neg v.off w.r - act Neg.neg u.off w.l,
    act neg u.perm w.l, act neg v.perm w.r⟩
def down (top : Bool) (s : S) (i j : Fin 64) : S :=
  let u := rule top i
  let v := rule top j
  ⟨64*s.g + digit s.r j - digit s.l i, nextRev s.l u, nextRev s.r v,
    s.a.down u v, s.b.down u v, s.c.down u v, s.d.down u v, s.e.down u v, s.f.down u v⟩

def Row.flip (w : Row) : Row := ⟨-w.d,w.r,w.l⟩
def flip (s : S) : S := ⟨-s.g,s.r,s.l,s.a.flip,s.b.flip,s.c.flip,s.d.flip,s.e.flip,s.f.flip⟩
def Row.pos (w : Row) : Row :=
  match w.l with
  | X | Y | Z | W | H | K => ⟨-w.d,neg w.l,neg w.r⟩
  | _ => w

/-- Sign changes and reordering put the left frame into canonical order.
The proof only needs invariance of the sum of squares under these operations. -/
def positive (s : S) : S := ⟨s.g,s.l,s.r,s.a.pos,s.b.pos,s.c.pos,s.d.pos,s.e.pos,s.f.pos⟩
def stage0 (s : S) : S :=
  if s.a.l = x then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e,s.f⟩ else
  if s.b.l = x then ⟨s.g,s.l,s.r,s.b,s.a,s.c,s.d,s.e,s.f⟩ else
  if s.c.l = x then ⟨s.g,s.l,s.r,s.c,s.b,s.a,s.d,s.e,s.f⟩ else
  if s.d.l = x then ⟨s.g,s.l,s.r,s.d,s.b,s.c,s.a,s.e,s.f⟩ else
  if s.e.l = x then ⟨s.g,s.l,s.r,s.e,s.b,s.c,s.d,s.a,s.f⟩ else
  ⟨s.g,s.l,s.r,s.f,s.b,s.c,s.d,s.e,s.a⟩
def stage1 (s : S) : S :=
  if s.b.l = y then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e,s.f⟩ else
  if s.c.l = y then ⟨s.g,s.l,s.r,s.a,s.c,s.b,s.d,s.e,s.f⟩ else
  if s.d.l = y then ⟨s.g,s.l,s.r,s.a,s.d,s.c,s.b,s.e,s.f⟩ else
  if s.e.l = y then ⟨s.g,s.l,s.r,s.a,s.e,s.c,s.d,s.b,s.f⟩ else
  ⟨s.g,s.l,s.r,s.a,s.f,s.c,s.d,s.e,s.b⟩
def stage2 (s : S) : S :=
  if s.c.l = z then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e,s.f⟩ else
  if s.d.l = z then ⟨s.g,s.l,s.r,s.a,s.b,s.d,s.c,s.e,s.f⟩ else
  if s.e.l = z then ⟨s.g,s.l,s.r,s.a,s.b,s.e,s.d,s.c,s.f⟩ else
  ⟨s.g,s.l,s.r,s.a,s.b,s.f,s.d,s.e,s.c⟩
def stage3 (s : S) : S :=
  if s.d.l = w then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e,s.f⟩ else
  if s.e.l = w then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.e,s.d,s.f⟩ else
  ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.f,s.e,s.d⟩
def stage4 (s : S) : S :=
  if s.e.l = h then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e,s.f⟩ else
  ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.f,s.e⟩
def orient (s : S) : S := stage4 (stage3 (stage2 (stage1 (stage0 (positive s)))))

def base (g : ℤ) (r : Bool) : S := ⟨g,r,r,⟨0,x,x⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨0,w,w⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩
def joints : List S := [
  ⟨1,true,false,⟨-2,x,K⟩,⟨0,y,x⟩,⟨0,z,w⟩,⟨0,w,y⟩,⟨0,h,h⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨-2,x,H⟩,⟨0,y,x⟩,⟨0,z,z⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨-2,x,H⟩,⟨0,y,x⟩,⟨0,z,z⟩,⟨0,w,w⟩,⟨0,h,y⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨-2,x,H⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨0,w,x⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨-2,x,H⟩,⟨0,y,y⟩,⟨0,z,w⟩,⟨0,w,x⟩,⟨0,h,z⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨-2,x,Z⟩,⟨0,y,x⟩,⟨0,z,w⟩,⟨0,w,h⟩,⟨0,h,y⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨-2,x,Z⟩,⟨0,y,x⟩,⟨0,z,k⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨-2,x,Z⟩,⟨0,y,y⟩,⟨0,z,x⟩,⟨0,w,w⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨-2,x,Z⟩,⟨0,y,y⟩,⟨0,z,h⟩,⟨0,w,k⟩,⟨0,h,w⟩,⟨0,k,x⟩⟩,
  ⟨1,true,false,⟨-2,x,Z⟩,⟨0,y,w⟩,⟨0,z,x⟩,⟨0,w,k⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,false,true,⟨0,x,K⟩,⟨-2,y,x⟩,⟨0,z,y⟩,⟨0,w,z⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,false,false,⟨0,x,X⟩,⟨-2,y,Z⟩,⟨0,z,w⟩,⟨0,w,k⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨-2,y,K⟩,⟨0,z,y⟩,⟨0,w,z⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨-2,y,K⟩,⟨0,z,z⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨-2,y,K⟩,⟨0,z,z⟩,⟨0,w,y⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨-2,y,H⟩,⟨0,z,y⟩,⟨0,w,w⟩,⟨0,h,z⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨-2,y,Z⟩,⟨0,z,w⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨-2,y,Z⟩,⟨0,z,k⟩,⟨0,w,x⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨-2,y,Z⟩,⟨0,z,x⟩,⟨0,w,k⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨-2,y,Z⟩,⟨0,z,y⟩,⟨0,w,h⟩,⟨0,h,x⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨-2,y,Z⟩,⟨0,z,h⟩,⟨0,w,y⟩,⟨0,h,x⟩,⟨0,k,k⟩⟩,
  ⟨1,true,true,⟨0,x,w⟩,⟨-2,y,x⟩,⟨0,z,y⟩,⟨0,w,h⟩,⟨0,h,z⟩,⟨0,k,k⟩⟩,
  ⟨1,false,true,⟨0,x,K⟩,⟨0,y,z⟩,⟨-2,z,x⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,false,false,⟨0,x,X⟩,⟨0,y,w⟩,⟨-2,z,Z⟩,⟨0,w,k⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,true,true,⟨0,x,X⟩,⟨0,y,h⟩,⟨-2,z,Z⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,true,⟨0,x,X⟩,⟨0,y,h⟩,⟨-2,z,Y⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,W⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,W⟩,⟨0,w,k⟩,⟨0,h,z⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,w⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,h⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,k⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,k⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,z⟩,⟨-2,z,K⟩,⟨0,w,y⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,z⟩,⟨-2,z,H⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,z⟩,⟨-2,z,Y⟩,⟨0,w,k⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨-2,z,K⟩,⟨0,w,z⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨-2,z,H⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨-2,z,H⟩,⟨0,w,k⟩,⟨0,h,y⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨-2,z,H⟩,⟨0,w,k⟩,⟨0,h,z⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨-2,z,Z⟩,⟨0,w,y⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨-2,z,Z⟩,⟨0,w,h⟩,⟨0,h,y⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨-2,z,Y⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,h⟩,⟨-2,z,Z⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,h⟩,⟨-2,z,Y⟩,⟨0,w,w⟩,⟨0,h,k⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,k⟩,⟨-2,z,W⟩,⟨0,w,y⟩,⟨0,h,z⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,k⟩,⟨-2,z,Z⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,x⟩,⟨-2,z,H⟩,⟨0,w,z⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,x⟩,⟨-2,z,Z⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,x⟩,⟨-2,z,Z⟩,⟨0,w,k⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,z⟩,⟨-2,z,W⟩,⟨0,w,x⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,z⟩,⟨-2,z,W⟩,⟨0,w,h⟩,⟨0,h,x⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨-2,z,H⟩,⟨0,w,x⟩,⟨0,h,z⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨-2,z,Z⟩,⟨0,w,x⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨-2,z,Z⟩,⟨0,w,x⟩,⟨0,h,k⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨-2,z,Z⟩,⟨0,w,h⟩,⟨0,h,x⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨-2,z,X⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,z⟩⟩,
  ⟨1,true,true,⟨0,x,y⟩,⟨0,y,w⟩,⟨-2,z,x⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,h⟩,⟨-2,z,W⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,x⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,h⟩,⟨-2,z,Z⟩,⟨0,w,x⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,h⟩,⟨-2,z,X⟩,⟨0,w,z⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,h⟩,⟨-2,z,X⟩,⟨0,w,k⟩,⟨0,h,z⟩,⟨0,k,w⟩⟩,
  ⟨1,true,true,⟨0,x,y⟩,⟨0,y,h⟩,⟨-2,z,x⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,k⟩,⟨-2,z,Z⟩,⟨0,w,x⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,k⟩,⟨-2,z,Z⟩,⟨0,w,w⟩,⟨0,h,x⟩,⟨0,k,h⟩⟩,
  ⟨1,true,true,⟨0,x,y⟩,⟨0,y,k⟩,⟨-2,z,x⟩,⟨0,w,z⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,true,⟨0,x,y⟩,⟨0,y,k⟩,⟨-2,z,x⟩,⟨0,w,w⟩,⟨0,h,z⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,x⟩,⟨-2,z,K⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,x⟩,⟨-2,z,H⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,x⟩,⟨-2,z,H⟩,⟨0,w,w⟩,⟨0,h,y⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,x⟩,⟨-2,z,W⟩,⟨0,w,y⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,x⟩,⟨-2,z,W⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,y⟩,⟨-2,z,W⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,x⟩⟩,
  ⟨1,true,true,⟨0,x,z⟩,⟨0,y,y⟩,⟨-2,z,x⟩,⟨0,w,k⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,w⟩,⟨-2,z,K⟩,⟨0,w,h⟩,⟨0,h,x⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,h⟩,⟨-2,z,Y⟩,⟨0,w,x⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,h⟩,⟨-2,z,Y⟩,⟨0,w,x⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,h⟩,⟨-2,z,X⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,K⟩,⟨0,w,h⟩,⟨0,h,y⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,K⟩,⟨0,w,h⟩,⟨0,h,z⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,H⟩,⟨0,w,k⟩,⟨0,h,y⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,H⟩,⟨0,w,k⟩,⟨0,h,z⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,Z⟩,⟨0,w,y⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,Z⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,Z⟩,⟨0,w,k⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,Z⟩,⟨0,w,k⟩,⟨0,h,h⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,Y⟩,⟨0,w,h⟩,⟨0,h,z⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,x⟩,⟨-2,z,Y⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,y⟩,⟨-2,z,H⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,x⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,x⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,k⟩,⟨0,h,x⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,y⟩,⟨-2,z,X⟩,⟨0,w,h⟩,⟨0,h,z⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,z⟩,⟨-2,z,K⟩,⟨0,w,x⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,true,true,⟨0,x,w⟩,⟨0,y,z⟩,⟨-2,z,x⟩,⟨0,w,k⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,true,true,⟨0,x,w⟩,⟨0,y,z⟩,⟨-2,z,x⟩,⟨0,w,k⟩,⟨0,h,h⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,x⟩,⟨-2,z,W⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,x⟩,⟨-2,z,Y⟩,⟨0,w,z⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,x⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,z⟩,⟨-2,z,Y⟩,⟨0,w,x⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,z⟩,⟨-2,z,Y⟩,⟨0,w,x⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,z⟩,⟨-2,z,X⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,k⟩,⟨-2,z,X⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,k⟩,⟨0,y,x⟩,⟨-2,z,W⟩,⟨0,w,y⟩,⟨0,h,h⟩,⟨0,k,z⟩⟩,
  ⟨1,true,false,⟨0,x,k⟩,⟨0,y,x⟩,⟨-2,z,W⟩,⟨0,w,z⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,k⟩,⟨0,y,x⟩,⟨-2,z,Y⟩,⟨0,w,z⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,k⟩,⟨0,y,y⟩,⟨-2,z,Z⟩,⟨0,w,w⟩,⟨0,h,h⟩,⟨0,k,x⟩⟩,
  ⟨1,false,true,⟨0,x,K⟩,⟨0,y,y⟩,⟨0,z,w⟩,⟨-2,w,x⟩,⟨0,h,h⟩,⟨0,k,z⟩⟩,
  ⟨1,false,true,⟨0,x,K⟩,⟨0,y,w⟩,⟨0,z,z⟩,⟨-2,w,x⟩,⟨0,h,h⟩,⟨0,k,y⟩⟩,
  ⟨1,false,true,⟨0,x,W⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨-2,w,x⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,false,true,⟨0,x,Z⟩,⟨0,y,k⟩,⟨0,z,y⟩,⟨-2,w,x⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨0,z,w⟩,⟨-2,w,Z⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨0,z,k⟩,⟨-2,w,Z⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨0,z,h⟩,⟨-2,w,Z⟩,⟨0,h,k⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨0,z,k⟩,⟨-2,w,Z⟩,⟨0,h,h⟩,⟨0,k,y⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨0,z,x⟩,⟨-2,w,Z⟩,⟨0,h,h⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨0,z,k⟩,⟨-2,w,Z⟩,⟨0,h,x⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,k⟩,⟨0,z,x⟩,⟨-2,w,Z⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,true,⟨0,x,y⟩,⟨0,y,k⟩,⟨0,z,z⟩,⟨-2,w,x⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,y⟩,⟨0,z,k⟩,⟨-2,w,Z⟩,⟨0,h,h⟩,⟨0,k,x⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,x⟩,⟨0,z,y⟩,⟨-2,w,Z⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,h⟩,⟨0,y,y⟩,⟨0,z,x⟩,⟨-2,w,Z⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,k⟩,⟨0,y,y⟩,⟨0,z,x⟩,⟨-2,w,Z⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,true,true,⟨0,x,k⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨-2,w,x⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,false,false,⟨0,x,Z⟩,⟨0,y,y⟩,⟨0,z,w⟩,⟨0,w,h⟩,⟨-2,h,X⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,z⟩,⟨0,z,h⟩,⟨0,w,w⟩,⟨-2,h,Y⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,k⟩,⟨0,z,y⟩,⟨0,w,h⟩,⟨-2,h,Z⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,k⟩,⟨0,z,h⟩,⟨0,w,y⟩,⟨-2,h,Z⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,x⟩,⟨0,z,w⟩,⟨0,w,h⟩,⟨-2,h,Z⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨0,z,x⟩,⟨0,w,k⟩,⟨-2,h,Z⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨-2,h,X⟩,⟨0,k,k⟩⟩,
  ⟨1,true,true,⟨0,x,y⟩,⟨0,y,w⟩,⟨0,z,z⟩,⟨0,w,k⟩,⟨-2,h,x⟩,⟨0,k,h⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,h⟩,⟨0,z,k⟩,⟨0,w,x⟩,⟨-2,h,Z⟩,⟨0,k,w⟩⟩,
  ⟨1,true,true,⟨0,x,z⟩,⟨0,y,k⟩,⟨0,z,y⟩,⟨0,w,h⟩,⟨-2,h,x⟩,⟨0,k,w⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨-2,h,X⟩,⟨0,k,k⟩⟩,
  ⟨1,true,false,⟨0,x,w⟩,⟨0,y,y⟩,⟨0,z,h⟩,⟨0,w,z⟩,⟨-2,h,X⟩,⟨0,k,k⟩⟩,
  ⟨1,false,false,⟨0,x,W⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨-2,k,X⟩⟩,
  ⟨1,false,true,⟨0,x,W⟩,⟨0,y,h⟩,⟨0,z,z⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨-2,k,x⟩⟩,
  ⟨1,false,true,⟨0,x,Y⟩,⟨0,y,w⟩,⟨0,z,k⟩,⟨0,w,z⟩,⟨0,h,h⟩,⟨-2,k,x⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,y⟩,⟨0,z,k⟩,⟨0,w,w⟩,⟨0,h,h⟩,⟨-2,k,Z⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,z⟩,⟨0,z,w⟩,⟨0,w,k⟩,⟨0,h,h⟩,⟨-2,k,Y⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨-2,k,Y⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,w⟩,⟨0,z,z⟩,⟨0,w,k⟩,⟨0,h,h⟩,⟨-2,k,Y⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,h⟩,⟨0,z,z⟩,⟨0,w,w⟩,⟨0,h,k⟩,⟨-2,k,Y⟩⟩,
  ⟨1,true,false,⟨0,x,x⟩,⟨0,y,h⟩,⟨0,z,w⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨-2,k,Z⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,w⟩,⟨0,z,x⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨-2,k,Z⟩⟩,
  ⟨1,true,false,⟨0,x,y⟩,⟨0,y,h⟩,⟨0,z,k⟩,⟨0,w,x⟩,⟨0,h,w⟩,⟨-2,k,Z⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,y⟩,⟨0,z,w⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨-2,k,X⟩⟩,
  ⟨1,true,false,⟨0,x,k⟩,⟨0,y,w⟩,⟨0,z,y⟩,⟨0,w,x⟩,⟨0,h,h⟩,⟨-2,k,Z⟩⟩,
  ⟨1,false,true,⟨2,x,y⟩,⟨0,y,X⟩,⟨0,z,h⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,false,false,⟨2,x,y⟩,⟨0,y,x⟩,⟨0,z,h⟩,⟨0,w,z⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,false,true,⟨2,x,y⟩,⟨0,y,z⟩,⟨0,z,w⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,X⟩⟩,
  ⟨1,false,false,⟨2,x,y⟩,⟨0,y,z⟩,⟨0,z,h⟩,⟨0,w,x⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,false,true,⟨2,x,y⟩,⟨0,y,z⟩,⟨0,z,k⟩,⟨0,w,X⟩,⟨0,h,h⟩,⟨0,k,w⟩⟩,
  ⟨1,false,true,⟨2,x,y⟩,⟨0,y,h⟩,⟨0,z,X⟩,⟨0,w,z⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,false,true,⟨2,x,y⟩,⟨0,y,h⟩,⟨0,z,X⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,false,false,⟨2,x,z⟩,⟨0,y,x⟩,⟨0,z,w⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,h⟩⟩,
  ⟨1,false,false,⟨2,x,z⟩,⟨0,y,y⟩,⟨0,z,x⟩,⟨0,w,h⟩,⟨0,h,w⟩,⟨0,k,k⟩⟩,
  ⟨1,false,false,⟨2,x,z⟩,⟨0,y,y⟩,⟨0,z,k⟩,⟨0,w,w⟩,⟨0,h,h⟩,⟨0,k,x⟩⟩,
  ⟨1,false,false,⟨2,x,z⟩,⟨0,y,k⟩,⟨0,z,x⟩,⟨0,w,y⟩,⟨0,h,w⟩,⟨0,k,h⟩⟩,
  ⟨1,false,false,⟨2,x,z⟩,⟨0,y,k⟩,⟨0,z,y⟩,⟨0,w,w⟩,⟨0,h,x⟩,⟨0,k,h⟩⟩,
  ⟨1,false,false,⟨2,x,w⟩,⟨0,y,x⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,y⟩⟩,
  ⟨1,false,false,⟨2,x,w⟩,⟨0,y,x⟩,⟨0,z,k⟩,⟨0,w,y⟩,⟨0,h,h⟩,⟨0,k,z⟩⟩,
  ⟨1,false,true,⟨2,x,w⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,k⟩,⟨0,k,X⟩⟩,
  ⟨1,false,true,⟨2,x,w⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨0,w,k⟩,⟨0,h,X⟩,⟨0,k,h⟩⟩,
  ⟨1,false,false,⟨2,x,w⟩,⟨0,y,h⟩,⟨0,z,y⟩,⟨0,w,z⟩,⟨0,h,k⟩,⟨0,k,x⟩⟩,
  ⟨1,false,true,⟨2,x,h⟩,⟨0,y,X⟩,⟨0,z,z⟩,⟨0,w,y⟩,⟨0,h,k⟩,⟨0,k,w⟩⟩,
  ⟨1,false,true,⟨2,x,h⟩,⟨0,y,z⟩,⟨0,z,X⟩,⟨0,w,w⟩,⟨0,h,y⟩,⟨0,k,k⟩⟩,
  ⟨1,false,true,⟨2,x,h⟩,⟨0,y,w⟩,⟨0,z,y⟩,⟨0,w,z⟩,⟨0,h,X⟩,⟨0,k,k⟩⟩,
  ⟨1,false,false,⟨2,x,k⟩,⟨0,y,x⟩,⟨0,z,w⟩,⟨0,w,h⟩,⟨0,h,z⟩,⟨0,k,y⟩⟩,
  ⟨1,false,false,⟨2,x,k⟩,⟨0,y,z⟩,⟨0,z,w⟩,⟨0,w,x⟩,⟨0,h,y⟩,⟨0,k,h⟩⟩,
  ⟨1,false,false,⟨2,x,k⟩,⟨0,y,w⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,x⟩,⟨0,k,y⟩⟩]
def near := base 0 false :: base 0 true :: joints
def Row.size (w : Row) := (w.d.natAbs + 2)^2
def size (s : S) := s.a.size + s.b.size + s.c.size + s.d.size + s.e.size + s.f.size
/-- Square both sides to test the sixth power using integers. -/
def leaf (p q : ℕ) (s : S) : Bool :=
  decide (size s ^ 6 * q^2 ≤ (64*p*(s.g.natAbs-1))^2)

/-- Consecutive blocks of children. A zero in the center vector
means that the offset can have either sign in that coordinate. -/
structure Block where
  lo : ℕ
  hi : ℕ
  mid : V ℤ
def Block.low (b : Block) (r : Bool) : ℤ := if r then 63 - (b.hi : ℤ) else b.lo
def Block.high (b : Block) (r : Bool) : ℤ := if r then 63 - (b.lo : ℤ) else b.hi
def Block.atAxis (b : Block) (k : A) := act Neg.neg b.mid k
def Block.rad (b : Block) (k : A) : ℕ := if b.atAxis k = 0 then 1 else 0

inductive Tree where
  | tip (i : Fin 64)
  | fork (b : Block) (a c : Tree)

def allA (f : A → Bool) :=
  f x && f y && f z && f w && f h && f k && f X && f Y && f Z && f W && f H && f K
def Block.inside (b : Block) (t : Bool) (i : Fin 64) :=
  let clk := fun r => decide (b.low r ≤ (digit r i : ℤ) ∧ (digit r i : ℤ) ≤ b.high r)
  clk false && clk true && allA (fun k =>
    decide ((act Neg.neg (rule t i).off k - b.atAxis k).natAbs ≤ b.rad k))
def contains (t : Bool) (i : Fin 64) : Tree → Bool
  | .tip j => decide (i = j)
  | .fork b l r => b.inside t i && (contains t i l || contains t i r)

def Row.upper (w : Row) (a b : Block) :=
  ((2*w.d + b.atAxis w.r - a.atAxis w.l).natAbs + b.rad w.r + a.rad w.l + 2)^2
def upper (s : S) (a b : Block) :=
  s.a.upper a b + s.b.upper a b + s.c.upper a b + s.d.upper a b + s.e.upper a b + s.f.upper a b
def sep (s : S) (a b : Block) :=
  (max (64*s.g + b.low s.r - a.high s.l) (-(64*s.g + b.high s.r - a.low s.l))).toNat
def coarse (p q : ℕ) (s : S) (a b : Block) :=
  decide (upper s a b ^ 6 * q^2 ≤ (64*p*(sep s a b-1))^2)
def walk (p q : ℕ) (t : Bool) (s : S) (f : S → Bool) : ℕ → Tree → Tree → Bool
  | _, .tip i, .tip j => f (down t s i j)
  | n+1, .fork a l r, .fork b u v =>
    coarse p q s a b ||
      (walk p q t s f n l u && walk p q t s f n l v &&
       walk p q t s f n r u && walk p q t s f n r v)
  | _, _, _ => false

def blocks : Tree :=
  (.fork ⟨0,63,⟨0,0,0,0,0,0⟩⟩
   (.fork ⟨0,31,⟨-1,0,0,0,0,0⟩⟩
    (.fork ⟨0,15,⟨-1,-1,0,0,0,0⟩⟩
     (.fork ⟨0,7,⟨-1,-1,-1,0,0,0⟩⟩
      (.fork ⟨0,3,⟨-1,-1,-1,-1,0,0⟩⟩
       (.fork ⟨0,1,⟨-1,-1,-1,-1,-1,0⟩⟩
        (.tip 0) (.tip 1)) (.fork ⟨2,3,⟨-1,-1,-1,-1,1,0⟩⟩
        (.tip 2) (.tip 3))) (.fork ⟨4,7,⟨-1,-1,-1,1,0,0⟩⟩
       (.fork ⟨4,5,⟨-1,-1,-1,1,1,0⟩⟩
        (.tip 4) (.tip 5)) (.fork ⟨6,7,⟨-1,-1,-1,1,-1,0⟩⟩
        (.tip 6) (.tip 7)))) (.fork ⟨8,15,⟨-1,-1,1,0,0,0⟩⟩
      (.fork ⟨8,11,⟨-1,-1,1,1,0,0⟩⟩
       (.fork ⟨8,9,⟨-1,-1,1,1,-1,0⟩⟩
        (.tip 8) (.tip 9)) (.fork ⟨10,11,⟨-1,-1,1,1,1,0⟩⟩
        (.tip 10) (.tip 11))) (.fork ⟨12,15,⟨-1,-1,1,-1,0,0⟩⟩
       (.fork ⟨12,13,⟨-1,-1,1,-1,1,0⟩⟩
        (.tip 12) (.tip 13)) (.fork ⟨14,15,⟨-1,-1,1,-1,-1,0⟩⟩
        (.tip 14) (.tip 15))))) (.fork ⟨16,31,⟨-1,1,0,0,0,0⟩⟩
     (.fork ⟨16,23,⟨-1,1,1,0,0,0⟩⟩
      (.fork ⟨16,19,⟨-1,1,1,-1,0,0⟩⟩
       (.fork ⟨16,17,⟨-1,1,1,-1,-1,0⟩⟩
        (.tip 16) (.tip 17)) (.fork ⟨18,19,⟨-1,1,1,-1,1,0⟩⟩
        (.tip 18) (.tip 19))) (.fork ⟨20,23,⟨-1,1,1,1,0,0⟩⟩
       (.fork ⟨20,21,⟨-1,1,1,1,1,0⟩⟩
        (.tip 20) (.tip 21)) (.fork ⟨22,23,⟨-1,1,1,1,-1,0⟩⟩
        (.tip 22) (.tip 23)))) (.fork ⟨24,31,⟨-1,1,-1,0,0,0⟩⟩
      (.fork ⟨24,27,⟨-1,1,-1,1,0,0⟩⟩
       (.fork ⟨24,25,⟨-1,1,-1,1,-1,0⟩⟩
        (.tip 24) (.tip 25)) (.fork ⟨26,27,⟨-1,1,-1,1,1,0⟩⟩
        (.tip 26) (.tip 27))) (.fork ⟨28,31,⟨-1,1,-1,-1,0,0⟩⟩
       (.fork ⟨28,29,⟨-1,1,-1,-1,1,0⟩⟩
        (.tip 28) (.tip 29)) (.fork ⟨30,31,⟨-1,1,-1,-1,-1,0⟩⟩
        (.tip 30) (.tip 31)))))) (.fork ⟨32,63,⟨1,0,0,0,0,0⟩⟩
    (.fork ⟨32,47,⟨1,1,0,0,0,0⟩⟩
     (.fork ⟨32,39,⟨1,1,-1,0,0,0⟩⟩
      (.fork ⟨32,35,⟨1,1,-1,-1,0,0⟩⟩
       (.fork ⟨32,33,⟨1,1,-1,-1,-1,0⟩⟩
        (.tip 32) (.tip 33)) (.fork ⟨34,35,⟨1,1,-1,-1,1,0⟩⟩
        (.tip 34) (.tip 35))) (.fork ⟨36,39,⟨1,1,-1,1,0,0⟩⟩
       (.fork ⟨36,37,⟨1,1,-1,1,1,0⟩⟩
        (.tip 36) (.tip 37)) (.fork ⟨38,39,⟨1,1,-1,1,-1,0⟩⟩
        (.tip 38) (.tip 39)))) (.fork ⟨40,47,⟨1,1,1,0,0,0⟩⟩
      (.fork ⟨40,43,⟨1,1,1,1,0,0⟩⟩
       (.fork ⟨40,41,⟨1,1,1,1,-1,0⟩⟩
        (.tip 40) (.tip 41)) (.fork ⟨42,43,⟨1,1,1,1,1,0⟩⟩
        (.tip 42) (.tip 43))) (.fork ⟨44,47,⟨1,1,1,-1,0,0⟩⟩
       (.fork ⟨44,45,⟨1,1,1,-1,1,0⟩⟩
        (.tip 44) (.tip 45)) (.fork ⟨46,47,⟨1,1,1,-1,-1,0⟩⟩
        (.tip 46) (.tip 47))))) (.fork ⟨48,63,⟨1,-1,0,0,0,0⟩⟩
     (.fork ⟨48,55,⟨1,-1,1,0,0,0⟩⟩
      (.fork ⟨48,51,⟨1,-1,1,-1,0,0⟩⟩
       (.fork ⟨48,49,⟨1,-1,1,-1,-1,0⟩⟩
        (.tip 48) (.tip 49)) (.fork ⟨50,51,⟨1,-1,1,-1,1,0⟩⟩
        (.tip 50) (.tip 51))) (.fork ⟨52,55,⟨1,-1,1,1,0,0⟩⟩
       (.fork ⟨52,53,⟨1,-1,1,1,1,0⟩⟩
        (.tip 52) (.tip 53)) (.fork ⟨54,55,⟨1,-1,1,1,-1,0⟩⟩
        (.tip 54) (.tip 55)))) (.fork ⟨56,63,⟨1,-1,-1,0,0,0⟩⟩
      (.fork ⟨56,59,⟨1,-1,-1,1,0,0⟩⟩
       (.fork ⟨56,57,⟨1,-1,-1,1,-1,0⟩⟩
        (.tip 56) (.tip 57)) (.fork ⟨58,59,⟨1,-1,-1,1,1,0⟩⟩
        (.tip 58) (.tip 59))) (.fork ⟨60,63,⟨1,-1,-1,-1,0,0⟩⟩
       (.fork ⟨60,61,⟨1,-1,-1,-1,1,0⟩⟩
        (.tip 60) (.tip 61)) (.fork ⟨62,63,⟨1,-1,-1,-1,-1,0⟩⟩
        (.tip 62) (.tip 63)))))))
def refineAll (p q : ℕ) (top : Bool) (s : S) (f : S → Bool) :=
  walk p q top s f 6 blocks blocks
def test (p q : ℕ) : ℕ → S → Bool
  | 0, s => leaf p q s
  | n+1, s => leaf p q s || refineAll p q false s (test p q n)
def check (p q depth : ℕ) (s : S) : Bool :=
  if s.g.natAbs ≤ 1 then decide (orient (if s.g < 0 then flip s else s) ∈ near)
  else test p q depth s
/-- Test all ordinary and cyclic pairs directly, including both directions.
Top gap zero handles interior edges and top gap one handles the closing edge.
At small gaps normalize back to the two equal-cell cases or 171 junctions. -/
def cert (p q depth : ℕ) :=
  (base 0 false :: joints).all (fun s => refineAll p q false s (check p q depth)) &&
  refineAll p q true (base 0 false) (check p q depth) && refineAll p q true (base 1 false) (check p q depth)

end FrameSix
end Arxiv.«2603.22010»

namespace Arxiv.«2603.22010».FrameSix
lemma inside_time {b : Block} {t : Bool} {i : Fin 64} (hb : b.inside t i = true) (r : Bool) :
    b.low r ≤ (digit r i : ℤ) ∧ (digit r i : ℤ) ≤ b.high r := by
  simp only [Block.inside,Bool.and_eq_true,decide_eq_true_eq] at hb
  cases r
  · exact hb.1.1
  · exact hb.1.2

lemma inside_axis {b : Block} {t : Bool} {i : Fin 64} (hb : b.inside t i = true) (k : A) :
    (act Neg.neg (rule t i).off k - b.atAxis k).natAbs ≤ b.rad k := by
  simp only [Block.inside,allA,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨_,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩⟩ := hb
  cases k <;> assumption

lemma coarse_sound {p q : ℕ} {s : S} {a b : Block} {t : Bool} {i j : Fin 64}
    (ha : a.inside t i = true) (hb : b.inside t j = true)
    (h : coarse p q s a b = true) : leaf p q (down t s i j) = true := by
  have hr (w : Row) : (w.down (rule t i) (rule t j)).size ≤ w.upper a b := by
    have hl := inside_axis ha w.l
    have hu := inside_axis hb w.r
    unfold Row.size Row.upper
    apply Nat.pow_le_pow_left
    simp only [Row.down]
    omega
  have hm : size (down t s i j) ≤ upper s a b := by
    simp only [size,upper,down]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hr s.a) (hr s.b)) (hr s.c)) (hr s.d)) (hr s.e)) (hr s.f)
  have hg : sep s a b ≤ (down t s i j).g.natAbs := by
    have hl := inside_time ha s.l
    have hu := inside_time hb s.r
    simp only [sep,down]
    omega
  apply decide_eq_true
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 6)).trans
    ((of_decide_eq_true h).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hg 1)) 2))

lemma walk_sound {p q : ℕ} {s : S} {t : Bool} {i j : Fin 64} {f : S → Bool}
    {n : ℕ} {a b : Tree} (ha : contains t i a = true) (hb : contains t j b = true)
    (h : walk p q t s f n a b = true) :
    leaf p q (down t s i j) = true ∨ f (down t s i j) = true := by
  induction n generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp only [walk,Bool.false_eq_true] at h
    · simp only [contains,decide_eq_true_eq] at ha hb
      subst_vars
      exact Or.inr h
  | succ n ih =>
    cases a <;> cases b <;> simp only [walk,Bool.false_eq_true] at h
    · simp only [contains,decide_eq_true_eq] at ha hb
      subst_vars
      exact Or.inr h
    · simp only [contains,Bool.and_eq_true,Bool.or_eq_true] at ha hb
      simp only [Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with h|h
      · exact Or.inl (coarse_sound ha.1 hb.1 h)
      rcases ha.2 with l|r <;> rcases hb.2 with u|v
      · exact ih l u h.1.1.1
      · exact ih l v h.1.1.2
      · exact ih r u h.1.2
      · exact ih r v h.2

lemma blocks_cover (t : Bool) (i : Fin 64) : contains t i blocks = true := by
  have hc : (List.finRange 64).all (fun j => contains false j blocks && contains true j blocks) = true := by
    decide +kernel
  have hh := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc i (by simp))
  cases t
  · exact hh.1
  · exact hh.2
end Arxiv.«2603.22010».FrameSix

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 90000000
namespace Arxiv.«2603.22010».FrameSix
noncomputable section
abbrev U := Set.Icc (0 : ℝ) 1
abbrev D := Set.Icc (-1 : ℝ) 1
abbrev P := V D
def val (u : P) : V ℝ := ⟨u.a,u.b,u.c,u.d,u.e,u.f⟩
def coord (u : P) (k : A) := act Neg.neg (val u) k
def opposite (u : D) : D := ⟨-u.val, by
  obtain ⟨ha,hb⟩ := u.property
  exact ⟨by linarith, by linarith⟩⟩

def Fits (u : P) (k : Child) (v : P) : Prop :=
  2*(u.a : ℝ) = (k.off.a : ℝ) + coord v k.perm.a ∧
  2*(u.b : ℝ) = (k.off.b : ℝ) + coord v k.perm.b ∧
  2*(u.c : ℝ) = (k.off.c : ℝ) + coord v k.perm.c ∧
  2*(u.d : ℝ) = (k.off.d : ℝ) + coord v k.perm.d ∧
  2*(u.e : ℝ) = (k.off.e : ℝ) + coord v k.perm.e ∧
  2*(u.f : ℝ) = (k.off.f : ℝ) + coord v k.perm.f

lemma halve (u : D) : (∃ v : D, 2*(u : ℝ) = -1 + (v : ℝ)) ∨
    (∃ v : D, 2*(u : ℝ) = 1 + (v : ℝ)) := by
  obtain ⟨ha,hb⟩ := u.property
  rcases le_total (u : ℝ) 0 with h|h
  · exact Or.inl ⟨⟨2*u.val+1, by constructor <;> linarith⟩, by dsimp; ring⟩
  · exact Or.inr ⟨⟨2*u.val-1, by constructor <;> linarith⟩, by dsimp; ring⟩

lemma cover (top : Bool) (u : P) : ∃ i : Fin 64, ∃ v : P, Fits u (rule top i) v := by
  rcases halve u.a with ⟨a,ha⟩|⟨a,ha⟩ <;>
    rcases halve u.b with ⟨b,hb⟩|⟨b,hb⟩ <;>
    rcases halve u.c with ⟨c,hc⟩|⟨c,hc⟩ <;>
    rcases halve u.d with ⟨d,hd⟩|⟨d,hd⟩ <;>
    rcases halve u.e with ⟨e,he⟩|⟨e,he⟩ <;>
    rcases halve u.f with ⟨f,hf⟩|⟨f,hf⟩
  · cases top
    · refine ⟨0,⟨f,e,c,d,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨0,⟨opposite a,b,c,d,opposite e,opposite f⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨1,⟨e,f,d,b,c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨1,⟨opposite f,d,c,a,b,opposite e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨3,⟨f,opposite d,b,e,a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨3,⟨d,opposite f,e,b,c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨2,⟨opposite d,e,b,c,f,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨2,⟨opposite f,e,c,d,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨7,⟨f,e,opposite c,b,a,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨7,⟨c,opposite e,opposite f,opposite a,b,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨6,⟨e,b,f,opposite c,d,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨6,⟨opposite f,d,opposite e,opposite a,c,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨4,⟨f,b,a,e,d,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨4,⟨opposite a,d,opposite f,e,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨5,⟨c,b,f,e,d,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨5,⟨f,opposite a,e,b,d,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨15,⟨f,d,opposite b,a,c,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨15,⟨b,d,opposite e,opposite f,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨14,⟨opposite e,opposite b,f,d,a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨14,⟨d,opposite e,f,opposite a,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨12,⟨f,opposite b,opposite d,c,a,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨12,⟨f,opposite a,c,opposite e,b,opposite d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨13,⟨opposite d,opposite b,f,a,c,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨13,⟨opposite e,f,opposite a,b,c,opposite d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨8,⟨f,e,c,d,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨8,⟨opposite d,c,opposite e,opposite f,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨9,⟨e,d,a,f,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨9,⟨opposite d,c,f,opposite a,b,opposite e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨11,⟨f,opposite b,d,c,a,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨11,⟨f,d,c,opposite a,b,opposite e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨10,⟨opposite b,a,f,d,e,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨10,⟨e,c,f,d,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨31,⟨f,c,opposite a,e,d,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨31,⟨e,opposite f,opposite a,opposite b,d,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨30,⟨e,opposite a,f,b,c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨30,⟨opposite f,opposite a,opposite b,d,opposite c,opposite e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨28,⟨f,opposite a,opposite d,b,e,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨28,⟨opposite d,e,opposite a,opposite f,opposite c,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨29,⟨opposite d,b,f,e,c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨29,⟨opposite f,e,opposite b,opposite a,opposite c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨24,⟨f,e,d,opposite a,b,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨24,⟨opposite b,opposite c,e,opposite f,d,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨25,⟨e,opposite c,b,d,opposite a,f⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨25,⟨e,opposite b,f,opposite c,d,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨27,⟨f,opposite a,b,d,e,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨27,⟨a,e,opposite f,opposite c,d,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨26,⟨opposite c,f,opposite a,b,d,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨26,⟨a,e,opposite b,f,opposite c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨16,⟨f,d,c,b,e,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨16,⟨opposite c,b,d,opposite e,opposite f,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨17,⟨e,a,c,d,b,f⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨17,⟨f,b,opposite e,opposite c,d,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨19,⟨f,e,a,c,b,opposite d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨19,⟨d,b,opposite f,e,opposite c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨18,⟨opposite d,e,a,f,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨18,⟨opposite f,d,e,b,opposite a,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨23,⟨f,d,c,e,b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨23,⟨opposite c,e,opposite f,d,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨22,⟨opposite e,b,c,d,opposite a,f⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨22,⟨e,d,b,f,opposite c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨20,⟨f,d,a,e,c,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨20,⟨a,d,b,opposite f,e,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨21,⟨opposite a,f,e,b,d,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨21,⟨a,d,f,e,opposite c,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨63,⟨f,e,opposite a,d,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨63,⟨opposite c,b,d,opposite e,a,opposite f⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨62,⟨e,c,f,d,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨62,⟨opposite f,d,opposite e,opposite c,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨60,⟨f,c,opposite d,opposite a,e,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨60,⟨d,e,opposite f,a,b,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨61,⟨d,e,c,opposite a,f,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨61,⟨opposite f,d,a,e,opposite c,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨56,⟨f,b,opposite c,opposite a,d,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨56,⟨opposite a,opposite c,e,opposite f,d,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨57,⟨e,opposite c,opposite a,f,b,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨57,⟨e,opposite a,f,opposite c,d,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨59,⟨f,c,d,b,opposite a,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨59,⟨opposite a,b,opposite f,e,opposite c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨58,⟨c,e,f,d,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨58,⟨b,e,opposite a,f,opposite c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨48,⟨f,d,c,opposite b,opposite a,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨48,⟨d,opposite b,e,opposite f,a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨49,⟨e,d,f,opposite b,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨49,⟨e,d,f,opposite b,a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨51,⟨f,opposite a,opposite b,opposite d,e,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨51,⟨d,opposite c,opposite f,e,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨50,⟨opposite d,opposite b,f,c,e,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨50,⟨opposite c,e,d,f,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨55,⟨f,d,c,b,opposite a,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨55,⟨opposite c,e,opposite f,d,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨54,⟨opposite e,d,b,f,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨54,⟨e,d,opposite c,f,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨52,⟨f,c,d,opposite a,opposite b,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨52,⟨opposite a,d,opposite c,opposite f,e,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨53,⟨opposite b,d,f,opposite a,e,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨53,⟨opposite a,d,f,e,opposite b,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨32,⟨opposite f,a,e,b,c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨32,⟨opposite e,opposite b,a,opposite c,opposite f,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨33,⟨e,a,f,b,c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨33,⟨f,opposite e,a,opposite b,opposite c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨35,⟨f,a,opposite d,c,b,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨35,⟨d,e,opposite f,a,opposite b,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨34,⟨opposite d,a,f,e,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨34,⟨opposite f,opposite c,e,a,d,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨39,⟨f,e,opposite c,b,a,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨39,⟨f,opposite c,d,a,opposite b,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨38,⟨e,d,opposite c,f,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨38,⟨opposite e,d,f,opposite c,a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨36,⟨opposite f,c,d,e,a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨36,⟨c,d,e,opposite f,a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨37,⟨c,a,d,e,f,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨37,⟨c,d,f,a,opposite b,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨47,⟨f,e,b,d,c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨47,⟨opposite b,e,opposite f,a,c,opposite d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨46,⟨e,d,f,b,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨46,⟨e,opposite b,a,c,f,opposite d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨44,⟨f,opposite d,c,opposite a,e,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨44,⟨f,a,opposite d,opposite c,opposite b,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨45,⟨opposite d,b,c,f,opposite a,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨45,⟨opposite c,f,a,opposite b,opposite d,e⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨40,⟨f,c,b,e,d,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨40,⟨f,a,d,e,opposite b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨41,⟨e,d,c,b,a,f⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨41,⟨e,f,a,opposite b,d,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨43,⟨f,c,opposite a,b,e,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨43,⟨opposite f,opposite c,d,e,a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
  · cases top
    · refine ⟨42,⟨opposite a,d,c,e,f,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]
    · refine ⟨42,⟨opposite c,e,f,a,opposite b,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he,hf]

def ix (top : Bool) (u : P) := (cover top u).choose
def tailP (top : Bool) (u : P) := (cover top u).choose_spec.choose
lemma fits (top : Bool) (u : P) :
    Fits u (rule top (ix top u)) (tailP top u) := (cover top u).choose_spec.choose_spec

abbrev Times := Bool → Bool → P → U
def advance (f : Times) (top r : Bool) (u : P) : U :=
  let i := ix top u
  let t := f false (nextRev r (rule top i)) (tailP top u)
  ⟨((digit r i : ℝ) + t.val)/64, by
    have hd : digit r i ≤ 63 := by unfold digit; split <;> omega
    have he : (digit r i : ℝ) ≤ 63 := by exact_mod_cast hd
    obtain ⟨ha,hb⟩ := t.property
    exact ⟨by positivity, by linarith⟩⟩

/-- The clock equation is monotone on a product of closed unit intervals.
Its least fixed point gives a real address without a series or a tie convention.
Reversal is carried in the state so that the operator stays monotone. -/
def clock : Times →o Times where
  toFun := advance
  monotone' := by
    intro f g h top r u
    change (advance f top r u).val ≤ (advance g top r u).val
    exact div_le_div_of_nonneg_right (add_le_add le_rfl
      (show (f _ _ _).val ≤ (g _ _ _).val from h false
        (nextRev r (rule top (ix top u))) (tailP top u))) (by norm_num)

def time (top r : Bool) (u : P) : ℝ := (clock.lfp top r u).val
lemma time_mem (top r : Bool) (u : P) : time top r u ∈ Set.Icc (0 : ℝ) 1 :=
  (clock.lfp top r u).property
lemma time_eq (top r : Bool) (u : P) :
    64 * time top r u = (digit r (ix top u) : ℝ) +
      time false (nextRev r (rule top (ix top u))) (tailP top u) := by
  have h := congrArg (fun f : Times => (f top r u).val) clock.map_lfp
  change ((digit r (ix top u) : ℝ) +
      time false (nextRev r (rule top (ix top u))) (tailP top u))/64 = time top r u at h
  linarith
end
end Arxiv.«2603.22010».FrameSix

namespace Arxiv.«2603.22010».FrameSix
noncomputable section
/-- Symmetrizing the two clocks makes reversal exact by algebra. -/
def τ (t r : Bool) (u : P) := (time t r u + 1 - time t (!r) u)/2
lemma τ_mem (t r : Bool) (u : P) : τ t r u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold τ
  obtain ⟨h,j⟩ := time_mem t r u
  obtain ⟨a,b⟩ := time_mem t (!r) u
  constructor <;> linarith

lemma τ_eq (t r : Bool) (u : P) :
    64 * τ t r u = (digit r (ix t u) : ℝ) +
      τ false (nextRev r (rule t (ix t u))) (tailP t u) := by
  have he : (digit r (ix t u) : ℝ) + digit (!r) (ix t u) = 63 := by
    exact_mod_cast (show digit r (ix t u) + digit (!r) (ix t u) = 63 by
      cases r <;> simp [digit] <;> omega)
  have hn : nextRev (!r) (rule t (ix t u)) = !nextRev r (rule t (ix t u)) := by
    unfold nextRev
    cases r <;> cases (rule t (ix t u)).rev <;> rfl
  have h := time_eq t (!r) u
  rw [hn] at h
  unfold τ
  linarith only [he,h,time_eq t r u]
end
end Arxiv.«2603.22010».FrameSix

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 25000000
namespace Arxiv.«2603.22010».FrameSix
noncomputable section

def Row.eval (w : Row) (u v : P) : ℝ := (w.d : ℝ) + coord v w.r - coord u w.l
def norm2 (s : S) (u v : P) :=
  s.a.eval u v ^ 2 + s.b.eval u v ^ 2 + s.c.eval u v ^ 2 + s.d.eval u v ^ 2 + s.e.eval u v ^ 2 + s.f.eval u v ^ 2
def cost (s : S) (u v : P) := (√(norm2 s u v)) ^ 6
def gap (t : Bool) (s : S) (u v : P) := |(s.g : ℝ) + τ t s.r v - τ t s.l u|
/-- The error e is in local sixth-power units and contracts by 64 per step. -/
def Safe (p q : ℕ) (e : ℝ) (t : Bool) (s : S) :=
  ∀ u v, cost s u v * q ≤ 64 * (p : ℝ) * gap t s u v + e

lemma coord_neg (u : P) (k : A) : coord u (neg k) = -coord u k := by
  cases k <;> simp [coord,neg,act]
lemma coord_bound (u : P) (k : A) : |coord u k| ≤ 1 := by
  have ha := abs_le.mpr u.a.property
  have hb := abs_le.mpr u.b.property
  have hc := abs_le.mpr u.c.property
  have hd := abs_le.mpr u.d.property
  have he := abs_le.mpr u.e.property
  have hf := abs_le.mpr u.f.property
  cases k <;> simp [coord,act,val,ha,hb,hc,hd,he,hf]

lemma coord_down (u v : P) (w : Child) (h : Fits u w v) (k : A) :
    ((act Neg.neg w.off k : ℤ) : ℝ) + coord v (act neg w.perm k) = 2 * coord u k := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  cases k <;> simp only [act,coord_neg,Int.cast_neg] <;>
    simp only [coord,val,act] at * <;> linarith

lemma row_down (u v : P) (t : Bool) (w : Row) :
    (w.down (rule t (ix t u)) (rule t (ix t v))).eval (tailP t u) (tailP t v)
      = 2 * w.eval u v := by
  simp only [Row.eval,Row.down]
  push_cast
  linarith only [coord_down _ _ _ (fits t u) w.l,coord_down _ _ _ (fits t v) w.r]

lemma cost_down (u v : P) (t : Bool) (s : S) :
    cost (down t s (ix t u) (ix t v)) (tailP t u) (tailP t v) = 64 * cost s u v := by
  have h : norm2 (down t s (ix t u) (ix t v)) (tailP t u) (tailP t v) =
      2^2 * norm2 s u v := by
    simp only [norm2,down,row_down]
    ring
  unfold cost
  rw [h,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma gap_down (u v : P) (t : Bool) (s : S) :
    gap false (down t s (ix t u) (ix t v)) (tailP t u) (tailP t v) = 64 * gap t s u v := by
  unfold gap
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 64), ← abs_mul]
  congr 1
  simp only [down]
  push_cast
  linarith only [τ_eq t s.l u,τ_eq t s.r v]

lemma row_pos (w : Row) (u v : P) : (w.pos.eval u v)^2 = (w.eval u v)^2 := by
  unfold Row.pos
  split <;> simp only [Row.eval,Int.cast_neg,coord_neg] <;> ring

lemma stage0_norm (s : S) (u v : P) : norm2 (stage0 s) u v = norm2 s u v := by
  unfold stage0
  split_ifs <;> simp only [norm2] <;> ac_rfl
lemma stage0_gap (s : S) (u v : P) : gap false (stage0 s) u v = gap false s u v := by
  unfold stage0
  split_ifs <;> rfl

lemma stage1_norm (s : S) (u v : P) : norm2 (stage1 s) u v = norm2 s u v := by
  unfold stage1
  split_ifs <;> simp only [norm2] <;> ac_rfl
lemma stage1_gap (s : S) (u v : P) : gap false (stage1 s) u v = gap false s u v := by
  unfold stage1
  split_ifs <;> rfl

lemma stage2_norm (s : S) (u v : P) : norm2 (stage2 s) u v = norm2 s u v := by
  unfold stage2
  split_ifs <;> simp only [norm2] <;> ac_rfl
lemma stage2_gap (s : S) (u v : P) : gap false (stage2 s) u v = gap false s u v := by
  unfold stage2
  split_ifs <;> rfl

lemma stage3_norm (s : S) (u v : P) : norm2 (stage3 s) u v = norm2 s u v := by
  unfold stage3
  split_ifs <;> simp only [norm2] <;> ac_rfl
lemma stage3_gap (s : S) (u v : P) : gap false (stage3 s) u v = gap false s u v := by
  unfold stage3
  split_ifs <;> rfl

lemma stage4_norm (s : S) (u v : P) : norm2 (stage4 s) u v = norm2 s u v := by
  unfold stage4
  split_ifs <;> simp only [norm2]
  ac_rfl
lemma stage4_gap (s : S) (u v : P) : gap false (stage4 s) u v = gap false s u v := by
  unfold stage4
  split_ifs <;> rfl

lemma norm_orient (s : S) (u v : P) : norm2 (orient s) u v = norm2 s u v := by
  rw [orient,stage4_norm,stage3_norm,stage2_norm,stage1_norm,stage0_norm]
  simp only [positive,norm2,row_pos]

lemma safe_orient {p q : ℕ} {e : ℝ} {s : S} (h : Safe p q e false (orient s)) :
    Safe p q e false s := by
  intro u v
  have hw := h u v
  have hg : gap false (orient s) u v = gap false s u v := by
    rw [orient,stage4_gap,stage3_gap,stage2_gap,stage1_gap,stage0_gap]
    rfl
  unfold cost at *
  rwa [norm_orient,hg] at hw

lemma safe_flip {p q : ℕ} {e : ℝ} {s : S} (h : Safe p q e false (flip s)) :
    Safe p q e false s := by
  intro u v
  have hw := h v u
  have hg : gap false (flip s) v u = gap false s u v := by
    simp only [gap,flip,Int.cast_neg]
    rw [← abs_neg ((s.g : ℝ) + _ - _)]
    congr 1
    ring
  have hn : norm2 (flip s) v u = norm2 s u v := by
    simp only [norm2,flip,Row.flip,Row.eval,Int.cast_neg]
    ring
  unfold cost at *
  rwa [hn,hg] at hw

lemma safe_reverse {p q : ℕ} {e : ℝ} (h : Safe p q e false (base 0 false)) :
    Safe p q e false (base 0 true) := by
  intro u v
  have hg : gap false (base 0 true) u v = gap false (base 0 false) u v := by
    simp only [gap,base,τ,Bool.not_true,Bool.not_false,Int.cast_zero]
    rw [← abs_neg (0 + (time false false v + 1 - time false true v) / 2 - _)]
    congr 1
    ring
  rw [hg]
  exact h u v
end
end Arxiv.«2603.22010».FrameSix

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2500000
namespace Arxiv.«2603.22010».FrameSix
noncomputable section

lemma row_bound (w : Row) (u v : P) :
    (w.eval u v)^2 ≤ (w.size : ℝ) := by
  rw [Row.size,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ |(w.d : ℝ)| + 2)]
  have hl := abs_le.mp (coord_bound u w.l)
  have hr := abs_le.mp (coord_bound v w.r)
  unfold Row.eval
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (w.d : ℝ),neg_le_abs (w.d : ℝ)]

lemma cost_sq_le (s : S) (u v : P) : cost s u v ^ 2 ≤ (size s : ℝ)^6 := by
  have hp : 0 ≤ norm2 s u v := by unfold norm2; positivity
  unfold cost
  rw [← pow_mul,mul_comm (6 : ℕ),pow_mul,Real.sq_sqrt hp]
  apply pow_le_pow_left₀ hp
  unfold norm2 size
  push_cast
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (row_bound _ _ _) (row_bound _ _ _)) (row_bound _ _ _)) (row_bound _ _ _)) (row_bound _ _ _)) (row_bound _ _ _)

lemma gap_bound (t : Bool) (s : S) (u v : P) :
    ((s.g.natAbs - 1 : ℕ) : ℝ) ≤ gap t s u v := by
  by_cases h : 1 ≤ s.g.natAbs
  · rw [Nat.cast_sub h,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs]
    have hu := τ_mem t s.l u
    have hv := τ_mem t s.r v
    unfold gap
    have he : |τ t s.l u - τ t s.r v| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hu.2,hv.1],by linarith [hv.2,hu.1]⟩
    rw [show (s.g : ℝ) + τ t s.r v - τ t s.l u =
      (s.g : ℝ) - (τ t s.l u - τ t s.r v) by ring]
    exact (sub_le_sub_left he _).trans (abs_sub_abs_le_abs_sub _ _)
  · rw [Nat.sub_eq_zero_of_le (by omega : s.g.natAbs ≤ 1),Nat.cast_zero]
    exact abs_nonneg _

lemma leaf_sound {p q : ℕ} {s : S} (h : leaf p q s = true) : Safe p q 0 false s := by
  intro u v
  have hh := of_decide_eq_true h
  have hc : (size s : ℝ)^6 * (q : ℝ)^2 ≤
      (64 * (p : ℝ) * ((s.g.natAbs - 1 : ℕ) : ℝ))^2 := by exact_mod_cast hh
  rw [add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_bound false s u v) (by positivity :
    (0 : ℝ) ≤ 64 * p))
  apply (sq_le_sq₀ (by unfold cost; positivity) (by positivity)).mp
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (cost_sq_le s u v) (sq_nonneg _)).trans hc

lemma subdivide {p q : ℕ} {e : ℝ} {t : Bool} {s : S} {f : S → Bool}
    (he : 0 ≤ e) (h : refineAll p q t s f = true) (hs : ∀ z, f z = true → Safe p q e false z) :
    Safe p q (e / 64) t s := by
  intro u v
  have hw : Safe p q e false (down t s (ix t u) (ix t v)) := by
    rcases walk_sound (blocks_cover t (ix t u)) (blocks_cover t (ix t v)) h with hl|hf
    · exact fun x y => (leaf_sound hl x y).trans (add_le_add le_rfl he)
    · exact hs _ hf
  have hz := hw (tailP t u) (tailP t v)
  rw [cost_down,gap_down] at hz
  linarith only [hz]

lemma test_sound (p q n : ℕ) (s : S) (h : test p q n s = true) : Safe p q 0 false s := by
  induction n generalizing s with
  | zero => exact leaf_sound h
  | succ n ih =>
    rw [test,Bool.or_eq_true] at h
    rcases h with h|h
    · exact leaf_sound h
    · simpa only [zero_div] using subdivide le_rfl h ih

def Ordinary (p q : ℕ) (e : ℝ) :=
  ∀ s ∈ (base 0 false :: joints), Safe p q e false s

lemma check_sound {p q depth : ℕ} {e : ℝ} (he : 0 ≤ e) (hs : Ordinary p q e)
    (s : S) (h : check p q depth s = true) : Safe p q e false s := by
  unfold check at h
  split at h
  · have hn : ∀ z ∈ near, Safe p q e false z := by
      intro z hz
      simp only [near,List.mem_cons] at hz
      rcases hz with rfl|rfl|hz
      · exact hs _ (List.mem_cons_self ..)
      · exact safe_reverse (hs _ (List.mem_cons_self ..))
      · exact hs _ (List.mem_cons_of_mem _ hz)
    have hh := safe_orient (hn _ (of_decide_eq_true h))
    split at hh
    · exact safe_flip hh
    · exact hh
  · intro u v
    exact (test_sound p q depth s h u v).trans (add_le_add le_rfl he)

lemma start_bound (p q : ℕ) : Ordinary p q (50000 * q) := by
  have hc : (base 0 false :: joints).all (fun s => decide (size s ≤ 36)) = true := by decide +kernel
  intro s hs u v
  have hh : size s ≤ 36 := of_decide_eq_true (List.all_eq_true.mp hc s hs)
  have he : (size s : ℝ) ≤ 36 := by exact_mod_cast hh
  have hw : cost s u v ≤ 50000 := by
    apply (sq_le_sq₀ (by unfold cost; positivity) (by norm_num)).mp
    exact (cost_sq_le s u v).trans ((pow_le_pow_left₀ (by positivity) he 6).trans (by norm_num))
  exact (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg q)).trans
    (le_add_of_nonneg_left (by unfold gap; positivity))

/-- The finite junction invariant initially holds with a uniform error.
Iterating it makes the error arbitrarily small, including at equal times. -/
lemma ordinary_bound {p q depth : ℕ} (hc : cert p q depth = true) : Ordinary p q 0 := by
  have hi (n : ℕ) : Ordinary p q (50000 * (q : ℝ) * (1/64 : ℝ)^n) := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using start_bound p q
    | succ n ih =>
      intro s hs
      simp only [cert,Bool.and_eq_true] at hc
      have hh := subdivide (by positivity) (List.all_eq_true.mp hc.1.1 s hs) (check_sound (by positivity) ih)
      rw [show 50000 * (q : ℝ) * (1/64 : ℝ)^(n+1) =
        50000 * (q : ℝ) * (1/64 : ℝ)^n / 64 by rw [pow_succ]; ring]
      exact hh
  intro s hs u v
  by_contra! h
  let d := cost s u v * q - 64 * (p : ℝ) * gap false s u v
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hd (by positivity : (0 : ℝ) < 50000 * q + 1)) (by norm_num : (1/64 : ℝ) < 1)
  have hw := (lt_div_iff₀ (by positivity : (0 : ℝ) < 50000 * q + 1)).mp hn
  unfold d at hw
  linarith only [hw,hi n s hs u v,show (0 : ℝ) ≤ (1/64 : ℝ)^n by positivity]

lemma cyclic_bound {p q depth : ℕ} (hc : cert p q depth = true) (g : ℤ) (hg : g = 0 ∨ g = 1) :
    Safe p q 0 true (base g false) := by
  have ho := check_sound (depth := depth) le_rfl (ordinary_bound hc)
  simp only [cert,Bool.and_eq_true] at hc
  rcases hg with rfl | rfl
  · simpa only [zero_div] using subdivide le_rfl hc.1.2 ho
  · simpa only [zero_div] using subdivide le_rfl hc.2 ho
end
end Arxiv.«2603.22010».FrameSix

set_option maxHeartbeats 400000000
set_option maxRecDepth 32000
namespace Arxiv.«2603.22010».FrameSix
theorem certificate : cert 2560 1 4 = true := by decide +kernel
end Arxiv.«2603.22010».FrameSix

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2500000
namespace Arxiv.«2603.22010»
namespace FrameSix
noncomputable section

abbrev Pt := Fin 6 → ℝ
def center (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : D :=
  ⟨2*x-1, by obtain ⟨a,b⟩ := hx; constructor <;> linarith⟩
def cube (x : Pt) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : P :=
  ⟨center (x 0) (hx 0),center (x 1) (hx 1),center (x 2) (hx 2),center (x 3) (hx 3),center (x 4) (hx 4),center (x 5) (hx 5)⟩
def length6 (x y : Pt) := (√(∑ j, (x j - y j)^2))^6

lemma rescale (g : ℤ) (x y : Pt) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    cost (base g false) (cube x hx) (cube y hy) = 64 * length6 x y := by
  have h : norm2 (base g false) (cube x hx) (cube y hy) =
      2^2 * (∑ j, (x j - y j)^2) := by
    simp [Fin.sum_univ_succ,norm2,base,Row.eval,coord,act,val,cube,center]
    ring
  unfold cost length6
  rw [h,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Sorting yields nonnegative forward gaps. The last rotation adds one
and every time appears once with each sign in the sum. -/
lemma sorted_tour {p q depth : ℕ} (hc : cert p q depth = true) (hq : 0 < q) {n : ℕ} (x : Fin n → Pt)
    (hx : ∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1)
    (hm : Monotone (fun i => τ true false (cube (x i) (hx i)))) :
    tourSum 6 x ≤ (p : ℝ) / q := by
  cases n with
  | zero =>
    simp only [tourSum,Finset.univ_eq_empty,Finset.sum_empty]
    positivity
  | succ n =>
    let t := fun i => τ true false (cube (x i) (hx i))
    let R := finRotate (n+1)
    let g := fun i : Fin (n+1) => if i = Fin.last n then (1 : ℤ) else 0
    have hgap (i : Fin (n+1)) : 0 ≤ (g i : ℝ) + t (R i) - t i := by
      by_cases hi : i = Fin.last n
      · have ht (k) : t k ∈ Set.Icc (0 : ℝ) 1 := τ_mem _ _ _
        simp only [g,ite_eq_left hi,Int.cast_one]
        linarith [(ht (R i)).1,(ht i).2]
      · simp only [g,ite_eq_right hi,Int.cast_zero,zero_add]
        exact sub_nonneg.mpr (hm ((lt_finRotate_iff_ne_last i).mpr hi).le)
    have he (i : Fin (n+1)) :
        length6 (x i) (x (R i)) * q ≤ (p : ℝ) * ((g i : ℝ) + t (R i) - t i) := by
      have hi : g i = 0 ∨ g i = 1 := by unfold g; split <;> simp
      have hh := cyclic_bound hc (g i) hi (cube (x i) (hx i)) (cube (x (R i)) (hx (R i)))
      rw [rescale,add_zero] at hh
      change 64 * length6 (x i) (x (R i)) * q ≤
        64 * (p : ℝ) * |(g i : ℝ) + t (R i) - t i| at hh
      rw [abs_of_nonneg (hgap i)] at hh
      linarith only [hh]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    have hg : ∑ i, (g i : ℝ) = 1 := by simp [g]
    rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      hg,Equiv.sum_comp R t,add_sub_cancel_right,mul_one] at hsum
    exact (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr hsum

theorem tour_of_cert {p q depth : ℕ} (hc : cert p q depth = true) (hq : 0 < q)
    (X : Finset (Fin 6 → ℝ)) (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : Fin X.card ≃ X, tourSum 6 (fun i => (σ i).1) ≤ (p : ℝ) / q := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let t := fun i => τ true false (cube (e i).val (hX _ (e i).property))
  let σ := (Tuple.sort t).trans e
  exact ⟨σ,sorted_tour hc hq (fun i => (σ i).val)
    (fun i => hX _ (σ i).property) (Tuple.monotone_sort t)⟩
end
end FrameSix

/-- The cyclic FrameSix construction bounds the sixth-power cost for every finite cloud. -/
theorem bollobas_meir_six_bound_2560 (X : Finset (Fin 6 → ℝ))
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : Fin X.card ≃ X, tourSum 6 (fun i => (σ i).1) ≤ (2560 : ℝ) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using FrameSix.tour_of_cert FrameSix.certificate (by decide) X hX

end Arxiv.«2603.22010»
