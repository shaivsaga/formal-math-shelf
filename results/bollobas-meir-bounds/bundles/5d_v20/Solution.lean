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
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

namespace Arxiv.«2603.22010»
noncomputable def tourSum (k : ℕ) {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i : Fin n, (√(∑ j, (x i j - x (finRotate n i) j) ^ 2)) ^ k

namespace FrameFive

/-!
## Cyclic five-dimensional FrameFive traversal

In the centered cube [-1,1]⁵, a child satisfies 2u = offset + perm(v).
Lowercase letters indicate positive axes and uppercase letters negative axes.
The cyclic top rule is used once, then the ordinary Gray-order rule repeats.
The child table records each clock reversal.
-/
inductive A where
  | x | y | z | w | h | X | Y | Z | W | H
  deriving DecidableEq
open A
structure V (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  deriving DecidableEq

def neg : A → A
  | x => X | y => Y | z => Z | X => x | Y => y | Z => z | w => W | W => w | h => H | H => h

def act {α : Type} (f : α → α) (v : V α) : A → α
  | x => v.a | y => v.b | z => v.c | X => f v.a | Y => f v.b | Z => f v.c | w => v.d | W => f v.d | h => v.e | H => f v.e

structure Child where
  off : V ℤ
  perm : V A
  rev : Bool

def rule (top : Bool) (i : Fin 32) : Child :=
  match i.val with
  | 0 => if top then ⟨⟨-1,-1,-1,-1,-1⟩,⟨X,z,w,h,Y⟩,false⟩ else ⟨⟨-1,-1,-1,-1,-1⟩,⟨y,w,z,h,X⟩,true⟩
  | 1 => if top then ⟨⟨-1,-1,-1,-1,1⟩,⟨w,z,h,X,y⟩,true⟩ else ⟨⟨-1,-1,-1,-1,1⟩,⟨h,w,z,X,y⟩,true⟩
  | 2 => if top then ⟨⟨-1,-1,-1,1,1⟩,⟨w,x,h,z,y⟩,false⟩ else ⟨⟨-1,-1,-1,1,1⟩,⟨h,w,x,z,y⟩,false⟩
  | 3 => if top then ⟨⟨-1,-1,-1,1,-1⟩,⟨h,W,X,z,Y⟩,true⟩ else ⟨⟨-1,-1,-1,1,-1⟩,⟨w,h,Y,z,X⟩,false⟩
  | 4 => if top then ⟨⟨-1,-1,1,1,-1⟩,⟨h,W,z,x,Y⟩,false⟩ else ⟨⟨-1,-1,1,1,-1⟩,⟨w,h,y,z,X⟩,true⟩
  | 5 => if top then ⟨⟨-1,-1,1,1,1⟩,⟨h,W,z,x,y⟩,true⟩ else ⟨⟨-1,-1,1,1,1⟩,⟨w,X,h,z,y⟩,true⟩
  | 6 => if top then ⟨⟨-1,-1,1,-1,1⟩,⟨h,W,x,Z,y⟩,false⟩ else ⟨⟨-1,-1,1,-1,1⟩,⟨w,Z,h,X,y⟩,false⟩
  | 7 => if top then ⟨⟨-1,-1,1,-1,-1⟩,⟨h,Y,W,Z,X⟩,false⟩ else ⟨⟨-1,-1,1,-1,-1⟩,⟨h,Z,w,y,X⟩,false⟩
  | 8 => if top then ⟨⟨-1,1,1,-1,-1⟩,⟨h,z,W,Y,X⟩,true⟩ else ⟨⟨-1,1,1,-1,-1⟩,⟨h,y,w,z,X⟩,true⟩
  | 9 => if top then ⟨⟨-1,1,1,-1,1⟩,⟨h,x,W,Y,z⟩,false⟩ else ⟨⟨-1,1,1,-1,1⟩,⟨z,w,h,X,y⟩,true⟩
  | 10 => if top then ⟨⟨-1,1,1,1,1⟩,⟨w,H,x,y,z⟩,true⟩ else ⟨⟨-1,1,1,1,1⟩,⟨x,w,h,z,y⟩,false⟩
  | 11 => if top then ⟨⟨-1,1,1,1,-1⟩,⟨w,H,z,y,X⟩,false⟩ else ⟨⟨-1,1,1,1,-1⟩,⟨H,w,y,z,X⟩,false⟩
  | 12 => if top then ⟨⟨-1,1,-1,1,-1⟩,⟨w,H,Y,z,X⟩,true⟩ else ⟨⟨-1,1,-1,1,-1⟩,⟨H,w,Y,z,X⟩,true⟩
  | 13 => if top then ⟨⟨-1,1,-1,1,1⟩,⟨h,W,x,z,y⟩,true⟩ else ⟨⟨-1,1,-1,1,1⟩,⟨W,h,x,z,y⟩,true⟩
  | 14 => if top then ⟨⟨-1,1,-1,-1,1⟩,⟨h,W,z,X,y⟩,false⟩ else ⟨⟨-1,1,-1,-1,1⟩,⟨W,h,z,X,y⟩,false⟩
  | 15 => if top then ⟨⟨-1,1,-1,-1,-1⟩,⟨X,H,z,w,Y⟩,true⟩ else ⟨⟨-1,1,-1,-1,-1⟩,⟨Y,h,z,w,X⟩,false⟩
  | 16 => if top then ⟨⟨1,1,-1,-1,-1⟩,⟨z,H,x,w,Y⟩,false⟩ else ⟨⟨1,1,-1,-1,-1⟩,⟨y,h,z,w,X⟩,true⟩
  | 17 => if top then ⟨⟨1,1,-1,-1,1⟩,⟨z,W,H,X,y⟩,true⟩ else ⟨⟨1,1,-1,-1,1⟩,⟨w,h,z,X,y⟩,true⟩
  | 18 => if top then ⟨⟨1,1,-1,1,1⟩,⟨x,W,H,z,y⟩,false⟩ else ⟨⟨1,1,-1,1,1⟩,⟨w,h,x,z,y⟩,false⟩
  | 19 => if top then ⟨⟨1,1,-1,1,-1⟩,⟨H,W,Y,z,X⟩,false⟩ else ⟨⟨1,1,-1,1,-1⟩,⟨h,w,Y,z,X⟩,false⟩
  | 20 => if top then ⟨⟨1,1,1,1,-1⟩,⟨H,W,z,y,X⟩,true⟩ else ⟨⟨1,1,1,1,-1⟩,⟨w,h,y,z,X⟩,true⟩
  | 21 => if top then ⟨⟨1,1,1,1,1⟩,⟨H,W,x,y,z⟩,false⟩ else ⟨⟨1,1,1,1,1⟩,⟨X,h,w,z,y⟩,true⟩
  | 22 => if top then ⟨⟨1,1,1,-1,1⟩,⟨W,x,H,Y,z⟩,true⟩ else ⟨⟨1,1,1,-1,1⟩,⟨Z,h,w,X,y⟩,false⟩
  | 23 => if top then ⟨⟨1,1,1,-1,-1⟩,⟨W,z,H,Y,X⟩,false⟩ else ⟨⟨1,1,1,-1,-1⟩,⟨Z,y,w,h,X⟩,false⟩
  | 24 => if top then ⟨⟨1,-1,1,-1,-1⟩,⟨W,Y,H,Z,X⟩,true⟩ else ⟨⟨1,-1,1,-1,-1⟩,⟨Y,Z,w,h,X⟩,true⟩
  | 25 => if top then ⟨⟨1,-1,1,-1,1⟩,⟨W,H,x,Z,y⟩,true⟩ else ⟨⟨1,-1,1,-1,1⟩,⟨H,Z,w,X,y⟩,true⟩
  | 26 => if top then ⟨⟨1,-1,1,1,1⟩,⟨W,H,z,x,y⟩,false⟩ else ⟨⟨1,-1,1,1,1⟩,⟨H,X,w,z,y⟩,false⟩
  | 27 => if top then ⟨⟨1,-1,1,1,-1⟩,⟨W,H,z,x,Y⟩,true⟩ else ⟨⟨1,-1,1,1,-1⟩,⟨W,z,y,h,X⟩,false⟩
  | 28 => if top then ⟨⟨1,-1,-1,1,-1⟩,⟨W,H,X,z,Y⟩,false⟩ else ⟨⟨1,-1,-1,1,-1⟩,⟨W,y,Z,h,X⟩,true⟩
  | 29 => if top then ⟨⟨1,-1,-1,1,1⟩,⟨x,W,h,z,y⟩,true⟩ else ⟨⟨1,-1,-1,1,1⟩,⟨H,w,x,z,y⟩,true⟩
  | 30 => if top then ⟨⟨1,-1,-1,-1,1⟩,⟨z,W,h,X,y⟩,false⟩ else ⟨⟨1,-1,-1,-1,1⟩,⟨H,w,z,X,y⟩,false⟩
  | _ => if top then ⟨⟨1,-1,-1,-1,-1⟩,⟨z,x,w,h,Y⟩,true⟩ else ⟨⟨1,-1,-1,-1,-1⟩,⟨H,y,z,w,X⟩,false⟩

def digit (r : Bool) (i : Fin 32) : ℕ := if r then 31 - i.val else i.val
def nextRev (r : Bool) (u : Child) := r ^^ u.rev

/-- One component of a displacement d + right(v) − left(u).
The integer d is measured in half cell widths. -/
structure Row where
  d : ℤ
  l : A
  r : A
  deriving DecidableEq
/-- A signed time gap, two reversal flags and the five spatial rows. -/
structure S where
  g : ℤ
  l : Bool
  r : Bool
  a : Row
  b : Row
  c : Row
  d : Row
  e : Row
  deriving DecidableEq

def Row.down (w : Row) (u v : Child) : Row :=
  ⟨2*w.d + act Neg.neg v.off w.r - act Neg.neg u.off w.l,
    act neg u.perm w.l, act neg v.perm w.r⟩
def down (top : Bool) (s : S) (i j : Fin 32) : S :=
  let u := rule top i
  let v := rule top j
  ⟨32*s.g + digit s.r j - digit s.l i, nextRev s.l u, nextRev s.r v,
    s.a.down u v, s.b.down u v, s.c.down u v, s.d.down u v, s.e.down u v⟩

def Row.flip (w : Row) : Row := ⟨-w.d,w.r,w.l⟩
def flip (s : S) : S := ⟨-s.g,s.r,s.l,s.a.flip,s.b.flip,s.c.flip,s.d.flip,s.e.flip⟩
def Row.pos (w : Row) : Row :=
  match w.l with
  | X | Y | Z | W | H => ⟨-w.d,neg w.l,neg w.r⟩
  | _ => w

/-- Sign changes and reordering put the left frame into canonical order.
The proof only needs invariance of the sum of squares under these operations. -/
def positive (s : S) : S := ⟨s.g,s.l,s.r,s.a.pos,s.b.pos,s.c.pos,s.d.pos,s.e.pos⟩
def stage0 (s : S) : S :=
  if s.a.l = x then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e⟩ else
  if s.b.l = x then ⟨s.g,s.l,s.r,s.b,s.a,s.c,s.d,s.e⟩ else
  if s.c.l = x then ⟨s.g,s.l,s.r,s.c,s.b,s.a,s.d,s.e⟩ else
  if s.d.l = x then ⟨s.g,s.l,s.r,s.d,s.b,s.c,s.a,s.e⟩ else
  ⟨s.g,s.l,s.r,s.e,s.b,s.c,s.d,s.a⟩
def stage1 (s : S) : S :=
  if s.b.l = y then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e⟩ else
  if s.c.l = y then ⟨s.g,s.l,s.r,s.a,s.c,s.b,s.d,s.e⟩ else
  if s.d.l = y then ⟨s.g,s.l,s.r,s.a,s.d,s.c,s.b,s.e⟩ else
  ⟨s.g,s.l,s.r,s.a,s.e,s.c,s.d,s.b⟩
def stage2 (s : S) : S :=
  if s.c.l = z then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e⟩ else
  if s.d.l = z then ⟨s.g,s.l,s.r,s.a,s.b,s.d,s.c,s.e⟩ else
  ⟨s.g,s.l,s.r,s.a,s.b,s.e,s.d,s.c⟩
def stage3 (s : S) : S :=
  if s.d.l = w then ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.d,s.e⟩ else
  ⟨s.g,s.l,s.r,s.a,s.b,s.c,s.e,s.d⟩
def orient (s : S) : S := stage3 (stage2 (stage1 (stage0 (positive s))))

def base (g : ℤ) (r : Bool) : S := ⟨g,r,r,⟨0,x,x⟩,⟨0,y,y⟩,⟨0,z,z⟩,⟨0,w,w⟩,⟨0,h,h⟩⟩
def joints : List S := [
  ⟨1,true,false,⟨-2,x,Z⟩,⟨0,y,y⟩,⟨0,z,x⟩,⟨0,w,w⟩,⟨0,h,h⟩⟩,
  ⟨1,true,true,⟨-2,x,Y⟩,⟨0,y,X⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,w⟩⟩,
  ⟨1,true,true,⟨-2,x,Y⟩,⟨0,y,w⟩,⟨0,z,X⟩,⟨0,w,h⟩,⟨0,h,z⟩⟩,
  ⟨1,true,true,⟨-2,x,Y⟩,⟨0,y,w⟩,⟨0,z,z⟩,⟨0,w,X⟩,⟨0,h,h⟩⟩,
  ⟨1,true,true,⟨-2,x,Y⟩,⟨0,y,h⟩,⟨0,z,z⟩,⟨0,w,w⟩,⟨0,h,X⟩⟩,
  ⟨1,false,true,⟨0,x,H⟩,⟨-2,y,Y⟩,⟨0,z,X⟩,⟨0,w,w⟩,⟨0,h,z⟩⟩,
  ⟨1,false,true,⟨0,x,H⟩,⟨-2,y,Y⟩,⟨0,z,z⟩,⟨0,w,X⟩,⟨0,h,w⟩⟩,
  ⟨1,false,false,⟨0,x,H⟩,⟨-2,y,X⟩,⟨0,z,z⟩,⟨0,w,w⟩,⟨0,h,y⟩⟩,
  ⟨1,false,true,⟨0,x,W⟩,⟨-2,y,Y⟩,⟨0,z,z⟩,⟨0,w,X⟩,⟨0,h,h⟩⟩,
  ⟨1,false,true,⟨0,x,W⟩,⟨-2,y,Y⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,X⟩⟩,
  ⟨1,false,false,⟨0,x,W⟩,⟨-2,y,X⟩,⟨0,z,z⟩,⟨0,w,y⟩,⟨0,h,h⟩⟩,
  ⟨1,false,true,⟨0,x,Z⟩,⟨-2,y,Y⟩,⟨0,z,h⟩,⟨0,w,w⟩,⟨0,h,X⟩⟩,
  ⟨1,false,false,⟨0,x,Z⟩,⟨-2,y,X⟩,⟨0,z,h⟩,⟨0,w,y⟩,⟨0,h,w⟩⟩,
  ⟨1,false,false,⟨0,x,Y⟩,⟨-2,y,X⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,w⟩⟩,
  ⟨1,false,true,⟨0,x,x⟩,⟨-2,y,Z⟩,⟨0,z,y⟩,⟨0,w,w⟩,⟨0,h,h⟩⟩,
  ⟨1,false,true,⟨0,x,x⟩,⟨-2,y,Y⟩,⟨0,z,z⟩,⟨0,w,w⟩,⟨0,h,h⟩⟩,
  ⟨1,false,true,⟨0,x,x⟩,⟨-2,y,Y⟩,⟨0,z,z⟩,⟨0,w,h⟩,⟨0,h,w⟩⟩,
  ⟨1,false,true,⟨0,x,x⟩,⟨0,y,z⟩,⟨-2,z,Y⟩,⟨0,w,w⟩,⟨0,h,h⟩⟩,
  ⟨1,true,false,⟨0,x,z⟩,⟨0,y,y⟩,⟨-2,z,X⟩,⟨0,w,w⟩,⟨0,h,h⟩⟩]
def near := base 0 false :: base 0 true :: joints
def Row.size (w : Row) := (w.d.natAbs + 2)^2
def size (s : S) := s.a.size + s.b.size + s.c.size + s.d.size + s.e.size
/-- Square both sides to test the fifth power using integers. -/
def leaf (p q : ℕ) (s : S) : Bool :=
  decide (size s ^ 5 * q^2 ≤ (32*p*(s.g.natAbs-1))^2)

/-- Binary prefixes of the reflected Gray order. A zero in the center vector
means that the offset can have either sign in that coordinate. -/
structure Block where
  lo : ℕ
  hi : ℕ
  mid : V ℤ
def Block.low (b : Block) (r : Bool) : ℤ := if r then 31 - (b.hi : ℤ) else b.lo
def Block.high (b : Block) (r : Bool) : ℤ := if r then 31 - (b.lo : ℤ) else b.hi
def Block.atAxis (b : Block) (k : A) := act Neg.neg b.mid k
def Block.rad (b : Block) (k : A) : ℕ := if b.atAxis k = 0 then 1 else 0

inductive Tree where
  | tip (i : Fin 32)
  | fork (b : Block) (a c : Tree)

def allA (f : A → Bool) :=
  f x && f y && f z && f w && f h && f X && f Y && f Z && f W && f H
def Block.inside (b : Block) (t : Bool) (i : Fin 32) :=
  let clk := fun r => decide (b.low r ≤ (digit r i : ℤ) ∧ (digit r i : ℤ) ≤ b.high r)
  clk false && clk true && allA (fun k =>
    decide ((act Neg.neg (rule t i).off k - b.atAxis k).natAbs ≤ b.rad k))
def contains (t : Bool) (i : Fin 32) : Tree → Bool
  | .tip j => decide (i = j)
  | .fork b l r => b.inside t i && (contains t i l || contains t i r)

def Row.upper (w : Row) (a b : Block) :=
  ((2*w.d + b.atAxis w.r - a.atAxis w.l).natAbs + b.rad w.r + a.rad w.l + 2)^2
def upper (s : S) (a b : Block) :=
  s.a.upper a b + s.b.upper a b + s.c.upper a b + s.d.upper a b + s.e.upper a b
def sep (s : S) (a b : Block) :=
  (max (32*s.g + b.low s.r - a.high s.l) (-(32*s.g + b.high s.r - a.low s.l))).toNat
def coarse (p q : ℕ) (s : S) (a b : Block) :=
  decide (upper s a b ^ 5 * q^2 ≤ (32*p*(sep s a b-1))^2)
def walk (p q : ℕ) (t : Bool) (s : S) (f : S → Bool) : ℕ → Tree → Tree → Bool
  | _, .tip i, .tip j => f (down t s i j)
  | n+1, .fork a l r, .fork b u v =>
    coarse p q s a b ||
      (walk p q t s f n l u && walk p q t s f n l v &&
       walk p q t s f n r u && walk p q t s f n r v)
  | _, _, _ => false

def blocks : Tree :=
  (.fork ⟨0,31,⟨0,0,0,0,0⟩⟩
   (.fork ⟨0,15,⟨-1,0,0,0,0⟩⟩
    (.fork ⟨0,7,⟨-1,-1,0,0,0⟩⟩
     (.fork ⟨0,3,⟨-1,-1,-1,0,0⟩⟩
      (.fork ⟨0,1,⟨-1,-1,-1,-1,0⟩⟩
       (.tip 0) (.tip 1)) (.fork ⟨2,3,⟨-1,-1,-1,1,0⟩⟩
       (.tip 2) (.tip 3))) (.fork ⟨4,7,⟨-1,-1,1,0,0⟩⟩
      (.fork ⟨4,5,⟨-1,-1,1,1,0⟩⟩
       (.tip 4) (.tip 5)) (.fork ⟨6,7,⟨-1,-1,1,-1,0⟩⟩
       (.tip 6) (.tip 7)))) (.fork ⟨8,15,⟨-1,1,0,0,0⟩⟩
     (.fork ⟨8,11,⟨-1,1,1,0,0⟩⟩
      (.fork ⟨8,9,⟨-1,1,1,-1,0⟩⟩
       (.tip 8) (.tip 9)) (.fork ⟨10,11,⟨-1,1,1,1,0⟩⟩
       (.tip 10) (.tip 11))) (.fork ⟨12,15,⟨-1,1,-1,0,0⟩⟩
      (.fork ⟨12,13,⟨-1,1,-1,1,0⟩⟩
       (.tip 12) (.tip 13)) (.fork ⟨14,15,⟨-1,1,-1,-1,0⟩⟩
       (.tip 14) (.tip 15))))) (.fork ⟨16,31,⟨1,0,0,0,0⟩⟩
    (.fork ⟨16,23,⟨1,1,0,0,0⟩⟩
     (.fork ⟨16,19,⟨1,1,-1,0,0⟩⟩
      (.fork ⟨16,17,⟨1,1,-1,-1,0⟩⟩
       (.tip 16) (.tip 17)) (.fork ⟨18,19,⟨1,1,-1,1,0⟩⟩
       (.tip 18) (.tip 19))) (.fork ⟨20,23,⟨1,1,1,0,0⟩⟩
      (.fork ⟨20,21,⟨1,1,1,1,0⟩⟩
       (.tip 20) (.tip 21)) (.fork ⟨22,23,⟨1,1,1,-1,0⟩⟩
       (.tip 22) (.tip 23)))) (.fork ⟨24,31,⟨1,-1,0,0,0⟩⟩
     (.fork ⟨24,27,⟨1,-1,1,0,0⟩⟩
      (.fork ⟨24,25,⟨1,-1,1,-1,0⟩⟩
       (.tip 24) (.tip 25)) (.fork ⟨26,27,⟨1,-1,1,1,0⟩⟩
       (.tip 26) (.tip 27))) (.fork ⟨28,31,⟨1,-1,-1,0,0⟩⟩
      (.fork ⟨28,29,⟨1,-1,-1,1,0⟩⟩
       (.tip 28) (.tip 29)) (.fork ⟨30,31,⟨1,-1,-1,-1,0⟩⟩
       (.tip 30) (.tip 31))))))
def refineAll (p q : ℕ) (top : Bool) (s : S) (f : S → Bool) :=
  walk p q top s f 5 blocks blocks
def test (p q : ℕ) : ℕ → S → Bool
  | 0, s => leaf p q s
  | n+1, s => leaf p q s || refineAll p q false s (test p q n)
def check (p q depth : ℕ) (s : S) : Bool :=
  if s.g.natAbs ≤ 1 then decide (orient (if s.g < 0 then flip s else s) ∈ near)
  else test p q depth s
/-- Test all ordinary and cyclic pairs directly, including both directions.
Top gap zero handles interior edges and top gap one handles the closing edge.
At small gaps normalize back to the two equal-cell cases or 19 junctions. -/
def cert (p q depth : ℕ) :=
  (base 0 false :: joints).all (fun s => refineAll p q false s (check p q depth)) &&
  refineAll p q true (base 0 false) (check p q depth) && refineAll p q true (base 1 false) (check p q depth)

end FrameFive
end Arxiv.«2603.22010»

namespace Arxiv.«2603.22010».FrameFive
lemma inside_time {b : Block} {t : Bool} {i : Fin 32} (hb : b.inside t i = true) (r : Bool) :
    b.low r ≤ (digit r i : ℤ) ∧ (digit r i : ℤ) ≤ b.high r := by
  simp only [Block.inside,Bool.and_eq_true,decide_eq_true_eq] at hb
  cases r
  · exact hb.1.1
  · exact hb.1.2

lemma inside_axis {b : Block} {t : Bool} {i : Fin 32} (hb : b.inside t i = true) (k : A) :
    (act Neg.neg (rule t i).off k - b.atAxis k).natAbs ≤ b.rad k := by
  simp only [Block.inside,allA,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨_,⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩⟩ := hb
  cases k <;> assumption

lemma coarse_sound {p q : ℕ} {s : S} {a b : Block} {t : Bool} {i j : Fin 32}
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
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hr s.a) (hr s.b))
      (hr s.c)) (hr s.d)) (hr s.e)
  have hg : sep s a b ≤ (down t s i j).g.natAbs := by
    have hl := inside_time ha s.l
    have hu := inside_time hb s.r
    simp only [sep,down]
    omega
  apply decide_eq_true
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 5)).trans
    ((of_decide_eq_true h).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hg 1)) 2))

lemma walk_sound {p q : ℕ} {s : S} {t : Bool} {i j : Fin 32} {f : S → Bool}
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

lemma blocks_cover (t : Bool) (i : Fin 32) : contains t i blocks = true := by
  have hc : (List.finRange 32).all (fun j => contains false j blocks && contains true j blocks) = true := by
    decide +kernel
  have hh := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc i (by simp))
  cases t
  · exact hh.1
  · exact hh.2
end Arxiv.«2603.22010».FrameFive

set_option autoImplicit false
set_option maxHeartbeats 20000000
namespace Arxiv.«2603.22010».FrameFive
noncomputable section
abbrev U := Set.Icc (0 : ℝ) 1
abbrev D := Set.Icc (-1 : ℝ) 1
abbrev P := V D
def val (u : P) : V ℝ := ⟨u.a,u.b,u.c,u.d,u.e⟩
def coord (u : P) (k : A) := act Neg.neg (val u) k
def opposite (u : D) : D := ⟨-u.val, by
  obtain ⟨ha,hb⟩ := u.property
  exact ⟨by linarith, by linarith⟩⟩

def Fits (u : P) (k : Child) (v : P) : Prop :=
  2*(u.a : ℝ) = (k.off.a : ℝ) + coord v k.perm.a ∧
  2*(u.b : ℝ) = (k.off.b : ℝ) + coord v k.perm.b ∧
  2*(u.c : ℝ) = (k.off.c : ℝ) + coord v k.perm.c ∧
  2*(u.d : ℝ) = (k.off.d : ℝ) + coord v k.perm.d ∧
  2*(u.e : ℝ) = (k.off.e : ℝ) + coord v k.perm.e

lemma halve (u : D) : (∃ v : D, 2*(u : ℝ) = -1 + (v : ℝ)) ∨
    (∃ v : D, 2*(u : ℝ) = 1 + (v : ℝ)) := by
  obtain ⟨ha,hb⟩ := u.property
  rcases le_total (u : ℝ) 0 with h|h
  · exact Or.inl ⟨⟨2*u.val+1, by constructor <;> linarith⟩, by dsimp; ring⟩
  · exact Or.inr ⟨⟨2*u.val-1, by constructor <;> linarith⟩, by dsimp; ring⟩

lemma cover (top : Bool) (u : P) : ∃ i : Fin 32, ∃ v : P, Fits u (rule top i) v := by
  rcases halve u.a with ⟨a,ha⟩|⟨a,ha⟩ <;>
    rcases halve u.b with ⟨b,hb⟩|⟨b,hb⟩ <;>
    rcases halve u.c with ⟨c,hc⟩|⟨c,hc⟩ <;>
    rcases halve u.d with ⟨d,hd⟩|⟨d,hd⟩ <;>
    rcases halve u.e with ⟨e,he⟩|⟨e,he⟩
  · cases top
    · refine ⟨0,⟨opposite e,a,c,b,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨0,⟨opposite a,opposite e,b,c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨1,⟨opposite d,e,c,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨1,⟨opposite d,e,b,a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨3,⟨opposite e,opposite c,d,a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨3,⟨opposite c,opposite e,d,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨2,⟨c,e,d,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨2,⟨b,e,d,a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨7,⟨opposite e,d,opposite b,c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨7,⟨opposite e,opposite b,opposite d,opposite c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨6,⟨opposite d,e,opposite b,a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨6,⟨c,e,opposite d,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨4,⟨opposite e,c,d,a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨4,⟨d,opposite e,c,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨5,⟨opposite b,e,d,a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨5,⟨d,e,c,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨15,⟨opposite e,opposite a,c,d,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨15,⟨opposite a,opposite e,c,d,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨14,⟨opposite d,e,c,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨14,⟨opposite d,e,c,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨12,⟨opposite e,opposite c,d,b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨12,⟨opposite e,opposite c,d,a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨13,⟨c,e,d,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨13,⟨c,e,d,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨8,⟨opposite e,b,d,c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨8,⟨opposite e,opposite d,b,opposite c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨9,⟨opposite d,e,a,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨9,⟨b,opposite d,e,opposite c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨11,⟨opposite e,c,d,b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨11,⟨opposite e,d,c,a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨10,⟨a,e,d,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨10,⟨c,d,e,a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨31,⟨opposite e,b,c,d,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨31,⟨b,opposite e,a,c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨30,⟨opposite d,e,c,b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨30,⟨opposite d,e,a,opposite b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨28,⟨opposite e,b,opposite c,opposite a,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨28,⟨opposite c,opposite e,d,opposite a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨29,⟨c,e,d,b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨29,⟨a,e,d,opposite b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨24,⟨opposite e,opposite a,opposite b,c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨24,⟨opposite e,opposite b,opposite d,opposite a,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨25,⟨opposite d,e,opposite b,c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨25,⟨c,e,opposite d,opposite a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨27,⟨opposite e,c,b,opposite a,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨27,⟨d,opposite e,c,opposite a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨26,⟨opposite b,e,d,c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨26,⟨d,e,c,opposite a,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨16,⟨opposite e,a,c,d,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨16,⟨c,opposite e,a,d,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨17,⟨opposite d,e,c,a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨17,⟨opposite d,e,a,opposite b,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨19,⟨opposite e,opposite c,d,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨19,⟨opposite e,opposite c,d,opposite b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨18,⟨c,e,d,a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨18,⟨a,e,d,opposite b,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨23,⟨opposite e,b,opposite a,c,d⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨23,⟨opposite e,opposite d,b,opposite a,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨22,⟨opposite d,e,opposite a,c,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨22,⟨b,opposite d,e,opposite a,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨20,⟨opposite e,c,d,a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨20,⟨opposite e,d,c,opposite b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
  · cases top
    · refine ⟨21,⟨opposite a,e,d,c,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]
    · refine ⟨21,⟨c,d,e,opposite b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc,hd,he]

def ix (top : Bool) (u : P) := (cover top u).choose
def tailP (top : Bool) (u : P) := (cover top u).choose_spec.choose
lemma fits (top : Bool) (u : P) :
    Fits u (rule top (ix top u)) (tailP top u) := (cover top u).choose_spec.choose_spec

abbrev Times := Bool → Bool → P → U
def advance (f : Times) (top r : Bool) (u : P) : U :=
  let i := ix top u
  let t := f false (nextRev r (rule top i)) (tailP top u)
  ⟨((digit r i : ℝ) + t.val)/32, by
    have hd : digit r i ≤ 31 := by unfold digit; split <;> omega
    have he : (digit r i : ℝ) ≤ 31 := by exact_mod_cast hd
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
    32 * time top r u = (digit r (ix top u) : ℝ) +
      time false (nextRev r (rule top (ix top u))) (tailP top u) := by
  have h := congrArg (fun f : Times => (f top r u).val) clock.map_lfp
  change ((digit r (ix top u) : ℝ) +
      time false (nextRev r (rule top (ix top u))) (tailP top u))/32 = time top r u at h
  linarith
end
end Arxiv.«2603.22010».FrameFive

namespace Arxiv.«2603.22010».FrameFive
noncomputable section
/-- Symmetrizing the two clocks makes reversal exact by algebra. -/
def τ (t r : Bool) (u : P) := (time t r u + 1 - time t (!r) u)/2
lemma τ_mem (t r : Bool) (u : P) : τ t r u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold τ
  obtain ⟨h,j⟩ := time_mem t r u
  obtain ⟨a,b⟩ := time_mem t (!r) u
  constructor <;> linarith

lemma τ_eq (t r : Bool) (u : P) :
    32 * τ t r u = (digit r (ix t u) : ℝ) +
      τ false (nextRev r (rule t (ix t u))) (tailP t u) := by
  have he : (digit r (ix t u) : ℝ) + digit (!r) (ix t u) = 31 := by
    exact_mod_cast (show digit r (ix t u) + digit (!r) (ix t u) = 31 by
      cases r <;> simp [digit] <;> omega)
  have hn : nextRev (!r) (rule t (ix t u)) = !nextRev r (rule t (ix t u)) := by
    unfold nextRev
    cases r <;> cases (rule t (ix t u)).rev <;> rfl
  have h := time_eq t (!r) u
  rw [hn] at h
  unfold τ
  linarith only [he,h,time_eq t r u]
end
end Arxiv.«2603.22010».FrameFive

set_option autoImplicit false
set_option maxHeartbeats 25000000
namespace Arxiv.«2603.22010».FrameFive
noncomputable section

def Row.eval (w : Row) (u v : P) : ℝ := (w.d : ℝ) + coord v w.r - coord u w.l
def norm2 (s : S) (u v : P) :=
  s.a.eval u v ^ 2 + s.b.eval u v ^ 2 + s.c.eval u v ^ 2 + s.d.eval u v ^ 2 + s.e.eval u v ^ 2
def cost (s : S) (u v : P) := (√(norm2 s u v)) ^ 5
def gap (t : Bool) (s : S) (u v : P) := |(s.g : ℝ) + τ t s.r v - τ t s.l u|
/-- The error e is in local fifth-power units and contracts by 32 per step. -/
def Safe (p q : ℕ) (e : ℝ) (t : Bool) (s : S) :=
  ∀ u v, cost s u v * q ≤ 32 * (p : ℝ) * gap t s u v + e

lemma coord_neg (u : P) (k : A) : coord u (neg k) = -coord u k := by
  cases k <;> simp [coord,neg,act]
lemma coord_bound (u : P) (k : A) : |coord u k| ≤ 1 := by
  have ha := abs_le.mpr u.a.property
  have hb := abs_le.mpr u.b.property
  have hc := abs_le.mpr u.c.property
  have hd := abs_le.mpr u.d.property
  have he := abs_le.mpr u.e.property
  cases k <;> simp [coord,act,val,ha,hb,hc,hd,he]

lemma coord_down (u v : P) (w : Child) (h : Fits u w v) (k : A) :
    ((act Neg.neg w.off k : ℤ) : ℝ) + coord v (act neg w.perm k) = 2 * coord u k := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  cases k <;> simp only [act,coord_neg,Int.cast_neg] <;>
    simp only [coord,val,act] at * <;> linarith

lemma row_down (u v : P) (t : Bool) (w : Row) :
    (w.down (rule t (ix t u)) (rule t (ix t v))).eval (tailP t u) (tailP t v)
      = 2 * w.eval u v := by
  simp only [Row.eval,Row.down]
  push_cast
  linarith only [coord_down _ _ _ (fits t u) w.l,coord_down _ _ _ (fits t v) w.r]

lemma cost_down (u v : P) (t : Bool) (s : S) :
    cost (down t s (ix t u) (ix t v)) (tailP t u) (tailP t v) = 32 * cost s u v := by
  have h : norm2 (down t s (ix t u) (ix t v)) (tailP t u) (tailP t v) =
      2^2 * norm2 s u v := by
    simp only [norm2,down,row_down]
    ring
  unfold cost
  rw [h,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma gap_down (u v : P) (t : Bool) (s : S) :
    gap false (down t s (ix t u) (ix t v)) (tailP t u) (tailP t v) = 32 * gap t s u v := by
  unfold gap
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 32), ← abs_mul]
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
  split_ifs <;> simp only [norm2]
  ac_rfl
lemma stage3_gap (s : S) (u v : P) : gap false (stage3 s) u v = gap false s u v := by
  unfold stage3
  split_ifs <;> rfl

lemma norm_orient (s : S) (u v : P) : norm2 (orient s) u v = norm2 s u v := by
  rw [orient,stage3_norm,stage2_norm,stage1_norm,stage0_norm]
  simp only [positive,norm2,row_pos]

lemma safe_orient {p q : ℕ} {e : ℝ} {s : S} (h : Safe p q e false (orient s)) :
    Safe p q e false s := by
  intro u v
  have hw := h u v
  have hg : gap false (orient s) u v = gap false s u v := by
    rw [orient,stage3_gap,stage2_gap,stage1_gap,stage0_gap]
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
end Arxiv.«2603.22010».FrameFive

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Arxiv.«2603.22010».FrameFive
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

lemma cost_sq_le (s : S) (u v : P) : cost s u v ^ 2 ≤ (size s : ℝ)^5 := by
  have hp : 0 ≤ norm2 s u v := by unfold norm2; positivity
  unfold cost
  rw [← pow_mul,mul_comm (5 : ℕ),pow_mul,Real.sq_sqrt hp]
  apply pow_le_pow_left₀ hp
  unfold norm2 size
  push_cast
  exact add_le_add (add_le_add (add_le_add (add_le_add (row_bound _ _ _) (row_bound _ _ _))
    (row_bound _ _ _)) (row_bound _ _ _)) (row_bound _ _ _)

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
  have hc : (size s : ℝ)^5 * (q : ℝ)^2 ≤
      (32 * (p : ℝ) * ((s.g.natAbs - 1 : ℕ) : ℝ))^2 := by exact_mod_cast hh
  rw [add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_bound false s u v) (by positivity :
    (0 : ℝ) ≤ 32 * p))
  apply (sq_le_sq₀ (by unfold cost; positivity) (by positivity)).mp
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (cost_sq_le s u v) (sq_nonneg _)).trans hc

lemma subdivide {p q : ℕ} {e : ℝ} {t : Bool} {s : S} {f : S → Bool}
    (he : 0 ≤ e) (h : refineAll p q t s f = true) (hs : ∀ z, f z = true → Safe p q e false z) :
    Safe p q (e / 32) t s := by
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

lemma start_bound (p q : ℕ) : Ordinary p q (6000 * q) := by
  have hc : (base 0 false :: joints).all (fun s => decide (size s ≤ 32)) = true := by decide +kernel
  intro s hs u v
  have hh : size s ≤ 32 := of_decide_eq_true (List.all_eq_true.mp hc s hs)
  have he : (size s : ℝ) ≤ 32 := by exact_mod_cast hh
  have hw : cost s u v ≤ 6000 := by
    apply (sq_le_sq₀ (by unfold cost; positivity) (by norm_num)).mp
    exact (cost_sq_le s u v).trans ((pow_le_pow_left₀ (by positivity) he 5).trans (by norm_num))
  exact (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg q)).trans
    (le_add_of_nonneg_left (by unfold gap; positivity))

/-- The finite junction invariant initially holds with a uniform error.
Iterating it makes the error arbitrarily small, including at equal times. -/
lemma ordinary_bound {p q depth : ℕ} (hc : cert p q depth = true) : Ordinary p q 0 := by
  have hi (n : ℕ) : Ordinary p q (6000 * (q : ℝ) * (1/32 : ℝ)^n) := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using start_bound p q
    | succ n ih =>
      intro s hs
      simp only [cert,Bool.and_eq_true] at hc
      have hh := subdivide (by positivity) (List.all_eq_true.mp hc.1.1 s hs) (check_sound (by positivity) ih)
      rw [show 6000 * (q : ℝ) * (1/32 : ℝ)^(n+1) =
        6000 * (q : ℝ) * (1/32 : ℝ)^n / 32 by rw [pow_succ]; ring]
      exact hh
  intro s hs u v
  by_contra! h
  let d := cost s u v * q - 32 * (p : ℝ) * gap false s u v
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hd (by positivity : (0 : ℝ) < 6000 * q + 1)) (by norm_num : (1/32 : ℝ) < 1)
  have hw := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6000 * q + 1)).mp hn
  unfold d at hw
  linarith only [hw,hi n s hs u v,show (0 : ℝ) ≤ (1/32 : ℝ)^n by positivity]

lemma cyclic_bound {p q depth : ℕ} (hc : cert p q depth = true) (g : ℤ) (hg : g = 0 ∨ g = 1) :
    Safe p q 0 true (base g false) := by
  have ho := check_sound (depth := depth) le_rfl (ordinary_bound hc)
  simp only [cert,Bool.and_eq_true] at hc
  rcases hg with rfl | rfl
  · simpa only [zero_div] using subdivide le_rfl hc.1.2 ho
  · simpa only [zero_div] using subdivide le_rfl hc.2 ho
end
end Arxiv.«2603.22010».FrameFive

set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
namespace Arxiv.«2603.22010».FrameFive
theorem certificate : cert 33039360303 100000000 10 = true := by decide +kernel
end Arxiv.«2603.22010».FrameFive

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Arxiv.«2603.22010»
namespace FrameFive
noncomputable section

abbrev Pt := Fin 5 → ℝ
def center (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : D :=
  ⟨2*x-1, by obtain ⟨a,b⟩ := hx; constructor <;> linarith⟩
def cube (x : Pt) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : P :=
  ⟨center (x 0) (hx 0),center (x 1) (hx 1),center (x 2) (hx 2),center (x 3) (hx 3),center (x 4) (hx 4)⟩
def length5 (x y : Pt) := (√(∑ j, (x j - y j)^2))^5

lemma rescale (g : ℤ) (x y : Pt) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    cost (base g false) (cube x hx) (cube y hy) = 32 * length5 x y := by
  have h : norm2 (base g false) (cube x hx) (cube y hy) =
      2^2 * (∑ j, (x j - y j)^2) := by
    simp [Fin.sum_univ_succ,norm2,base,Row.eval,coord,act,val,cube,center]
    ring
  unfold cost length5
  rw [h,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Sorting yields nonnegative forward gaps. The last rotation adds one
and every time appears once with each sign in the sum. -/
lemma sorted_tour {p q depth : ℕ} (hc : cert p q depth = true) (hq : 0 < q) {n : ℕ} (x : Fin n → Pt)
    (hx : ∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1)
    (hm : Monotone (fun i => τ true false (cube (x i) (hx i)))) :
    tourSum 5 x ≤ (p : ℝ) / q := by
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
        length5 (x i) (x (R i)) * q ≤ (p : ℝ) * ((g i : ℝ) + t (R i) - t i) := by
      have hi : g i = 0 ∨ g i = 1 := by unfold g; split <;> simp
      have hh := cyclic_bound hc (g i) hi (cube (x i) (hx i)) (cube (x (R i)) (hx (R i)))
      rw [rescale,add_zero] at hh
      change 32 * length5 (x i) (x (R i)) * q ≤
        32 * (p : ℝ) * |(g i : ℝ) + t (R i) - t i| at hh
      rw [abs_of_nonneg (hgap i)] at hh
      linarith only [hh]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    have hg : ∑ i, (g i : ℝ) = 1 := by simp [g]
    rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      hg,Equiv.sum_comp R t,add_sub_cancel_right,mul_one] at hsum
    exact (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr hsum

theorem tour_of_cert {p q depth : ℕ} (hc : cert p q depth = true) (hq : 0 < q)
    (X : Finset (Fin 5 → ℝ)) (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : Fin X.card ≃ X, tourSum 5 (fun i => (σ i).1) ≤ (p : ℝ) / q := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let t := fun i => τ true false (cube (e i).val (hX _ (e i).property))
  let σ := (Tuple.sort t).trans e
  exact ⟨σ,sorted_tour hc hq (fun i => (σ i).val)
    (fun i => hX _ (σ i).property) (Tuple.monotone_sort t)⟩
end
end FrameFive

/-- The cyclic FrameFive construction bounds the fifth-power cost for every finite cloud. -/
theorem bollobas_meir_five_bound_330_394 (X : Finset (Fin 5 → ℝ))
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : Fin X.card ≃ X, tourSum 5 (fun i => (σ i).1) ≤ (33039360303 : ℝ) / 100000000 := by
  simpa only [Nat.cast_ofNat] using FrameFive.tour_of_cert FrameFive.certificate (by decide) X hX

end Arxiv.«2603.22010»
