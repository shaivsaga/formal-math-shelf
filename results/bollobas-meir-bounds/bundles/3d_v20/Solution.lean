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
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arxiv.«2603.22010»
noncomputable def tourSum (k : ℕ) {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i : Fin n, (√(∑ j, (x i j - x (finRotate n i) j) ^ 2)) ^ k

namespace FrameThree

/-!
## Four mutually recursive traversals

At each step 2u = offset + perm(v) in the centered cube. Lowercase axes
are positive and uppercase axes negative. A child selects its own traversal
and clock direction. The root closes the tour and is used only once.
-/
inductive A where
  | x | y | z | X | Y | Z
  deriving DecidableEq
open A
structure V (α : Type) where
  a : α
  b : α
  c : α
  deriving DecidableEq

def neg : A → A
  | x => X | y => Y | z => Z | X => x | Y => y | Z => z

def act {α : Type} (f : α → α) (v : V α) : A → α
  | x => v.a | y => v.b | z => v.c | X => f v.a | Y => f v.b | Z => f v.c

inductive Mode where
  | first | second | third | fourth | root
  deriving DecidableEq

structure Child where
  off : V ℤ
  perm : V A
  rev : Bool
  mode : Mode

def rule (top : Mode) (i : Fin 8) : Child :=
  match top, i.val with
  | .first, 0 => ⟨⟨-1,-1,-1⟩,⟨Y,X,z⟩,false,.first⟩
  | .first, 1 => ⟨⟨1,-1,-1⟩,⟨x,Z,y⟩,true,.fourth⟩
  | .first, 2 => ⟨⟨1,1,-1⟩,⟨z,x,Y⟩,true,.fourth⟩
  | .first, 3 => ⟨⟨-1,1,-1⟩,⟨Z,x,Y⟩,false,.third⟩
  | .first, 4 => ⟨⟨-1,1,1⟩,⟨Z,x,y⟩,true,.third⟩
  | .first, 5 => ⟨⟨1,1,1⟩,⟨x,z,Y⟩,true,.fourth⟩
  | .first, 6 => ⟨⟨1,-1,1⟩,⟨z,X,y⟩,true,.fourth⟩
  | .first, _ => ⟨⟨-1,-1,1⟩,⟨Y,z,x⟩,true,.third⟩
  | .second, 0 => ⟨⟨-1,-1,-1⟩,⟨Y,X,z⟩,false,.first⟩
  | .second, 1 => ⟨⟨1,-1,-1⟩,⟨x,Z,y⟩,true,.fourth⟩
  | .second, 2 => ⟨⟨1,1,-1⟩,⟨x,y,Z⟩,true,.third⟩
  | .second, 3 => ⟨⟨1,1,1⟩,⟨x,y,z⟩,false,.third⟩
  | .second, 4 => ⟨⟨1,-1,1⟩,⟨x,Z,Y⟩,false,.fourth⟩
  | .second, 5 => ⟨⟨-1,-1,1⟩,⟨Z,Y,x⟩,false,.first⟩
  | .second, 6 => ⟨⟨-1,1,1⟩,⟨Y,x,z⟩,true,.fourth⟩
  | .second, _ => ⟨⟨-1,1,-1⟩,⟨z,x,Y⟩,true,.third⟩
  | .third, 0 => ⟨⟨-1,-1,-1⟩,⟨Y,X,z⟩,false,.third⟩
  | .third, 1 => ⟨⟨1,-1,-1⟩,⟨z,Y,X⟩,false,.third⟩
  | .third, 2 => ⟨⟨1,1,-1⟩,⟨z,y,X⟩,true,.third⟩
  | .third, 3 => ⟨⟨-1,1,-1⟩,⟨X,Y,Z⟩,true,.fourth⟩
  | .third, 4 => ⟨⟨-1,1,1⟩,⟨X,Y,z⟩,false,.fourth⟩
  | .third, 5 => ⟨⟨1,1,1⟩,⟨x,z,Y⟩,true,.fourth⟩
  | .third, 6 => ⟨⟨1,-1,1⟩,⟨z,X,y⟩,true,.fourth⟩
  | .third, _ => ⟨⟨-1,-1,1⟩,⟨Y,z,x⟩,true,.third⟩
  | .fourth, 0 => ⟨⟨-1,-1,-1⟩,⟨Y,X,z⟩,false,.third⟩
  | .fourth, 1 => ⟨⟨1,-1,-1⟩,⟨z,Y,X⟩,false,.third⟩
  | .fourth, 2 => ⟨⟨1,1,-1⟩,⟨Y,z,X⟩,false,.fourth⟩
  | .fourth, 3 => ⟨⟨1,1,1⟩,⟨x,y,z⟩,false,.first⟩
  | .fourth, 4 => ⟨⟨1,-1,1⟩,⟨z,X,y⟩,true,.fourth⟩
  | .fourth, 5 => ⟨⟨-1,-1,1⟩,⟨Z,Y,x⟩,false,.first⟩
  | .fourth, 6 => ⟨⟨-1,1,1⟩,⟨Y,x,z⟩,true,.fourth⟩
  | .fourth, _ => ⟨⟨-1,1,-1⟩,⟨z,x,Y⟩,true,.third⟩
  | .root, 0 => ⟨⟨1,1,1⟩,⟨x,y,z⟩,false,.first⟩
  | .root, 1 => ⟨⟨1,-1,1⟩,⟨z,X,y⟩,true,.fourth⟩
  | .root, 2 => ⟨⟨-1,-1,1⟩,⟨Z,X,y⟩,false,.fourth⟩
  | .root, 3 => ⟨⟨-1,1,1⟩,⟨X,y,z⟩,true,.first⟩
  | .root, 4 => ⟨⟨-1,1,-1⟩,⟨y,z,X⟩,true,.fourth⟩
  | .root, 5 => ⟨⟨-1,-1,-1⟩,⟨Z,Y,X⟩,true,.third⟩
  | .root, 6 => ⟨⟨1,-1,-1⟩,⟨z,Y,X⟩,false,.third⟩
  | .root, _ => ⟨⟨1,1,-1⟩,⟨Y,z,X⟩,false,.fourth⟩

def digit (r : Bool) (i : Fin 8) : ℕ := if r then 7 - i.val else i.val
def nextRev (r : Bool) (u : Child) := r ^^ u.rev

/-- One component of a displacement d + right(v) − left(u).
The integer d is measured in half cell widths. -/
structure Row where
  d : ℤ
  l : A
  r : A
  deriving DecidableEq
/-- A signed time gap, two reversal flags and the three spatial rows. -/
structure S where
  g : ℤ
  l : Bool
  r : Bool
  ml : Mode
  mr : Mode
  a : Row
  b : Row
  c : Row
  deriving DecidableEq

def Row.down (w : Row) (u v : Child) : Row :=
  ⟨2*w.d + act Neg.neg v.off w.r - act Neg.neg u.off w.l,
    act neg u.perm w.l, act neg v.perm w.r⟩
def down (s : S) (i j : Fin 8) : S :=
  let u := rule s.ml i
  let v := rule s.mr j
  ⟨8*s.g + digit s.r j - digit s.l i, nextRev s.l u, nextRev s.r v, u.mode, v.mode,
    s.a.down u v, s.b.down u v, s.c.down u v⟩

def Row.flip (w : Row) : Row := ⟨-w.d,w.r,w.l⟩
def flip (s : S) : S := ⟨-s.g,s.r,s.l,s.mr,s.ml,s.a.flip,s.b.flip,s.c.flip⟩
def Row.pos (w : Row) : Row :=
  match w.l with
  | X | Y | Z => ⟨-w.d,neg w.l,neg w.r⟩
  | _ => w

/-- Sign changes and reordering put the left frame into canonical order.
The proof only needs invariance of the sum of squares under these operations. -/
def orient (s : S) : S :=
  let a := s.a.pos
  let b := s.b.pos
  let c := s.c.pos
  if a.l = x then
    if b.l = y then ⟨s.g,s.l,s.r,s.ml,s.mr,a,b,c⟩ else ⟨s.g,s.l,s.r,s.ml,s.mr,a,c,b⟩
  else if b.l = x then
    if a.l = y then ⟨s.g,s.l,s.r,s.ml,s.mr,b,a,c⟩ else ⟨s.g,s.l,s.r,s.ml,s.mr,b,c,a⟩
  else if a.l = y then ⟨s.g,s.l,s.r,s.ml,s.mr,c,a,b⟩ else ⟨s.g,s.l,s.r,s.ml,s.mr,c,b,a⟩

def same (m : Mode) (g : ℤ) (r : Bool) : S :=
  ⟨g,r,r,m,m,⟨0,x,x⟩,⟨0,y,y⟩,⟨0,z,z⟩⟩
def base := same .root
def joints : List S := [
  ⟨1,false,false,.fourth,.first,⟨-2,x,Z⟩,⟨0,y,X⟩,⟨0,z,y⟩⟩,
  ⟨1,false,true,.fourth,.first,⟨-2,x,Y⟩,⟨0,y,z⟩,⟨0,z,x⟩⟩,
  ⟨1,false,true,.fourth,.fourth,⟨-2,x,X⟩,⟨0,y,Z⟩,⟨0,z,Y⟩⟩,
  ⟨1,false,false,.third,.fourth,⟨0,x,x⟩,⟨-2,y,Z⟩,⟨0,z,Y⟩⟩,
  ⟨1,false,true,.third,.third,⟨0,x,x⟩,⟨-2,y,Y⟩,⟨0,z,z⟩⟩,
  ⟨1,false,false,.third,.third,⟨0,x,y⟩,⟨-2,y,Z⟩,⟨0,z,X⟩⟩,
  ⟨1,false,true,.first,.fourth,⟨0,x,z⟩,⟨-2,y,X⟩,⟨0,z,y⟩⟩,
  ⟨1,true,true,.fourth,.third,⟨0,x,Z⟩,⟨0,y,x⟩,⟨-2,z,Y⟩⟩,
  ⟨1,true,true,.first,.fourth,⟨0,x,Y⟩,⟨0,y,z⟩,⟨-2,z,X⟩⟩,
  ⟨1,true,true,.fourth,.third,⟨0,x,x⟩,⟨0,y,Z⟩,⟨-2,z,Y⟩⟩,
  ⟨1,true,false,.third,.third,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,Z⟩⟩,
  ⟨1,true,false,.fourth,.third,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,Z⟩⟩,
  ⟨1,true,false,.fourth,.fourth,⟨0,x,x⟩,⟨0,y,y⟩,⟨-2,z,Z⟩⟩,
  ⟨1,true,false,.first,.third,⟨0,x,y⟩,⟨0,y,x⟩,⟨-2,z,Z⟩⟩,
  ⟨1,true,false,.third,.first,⟨0,x,y⟩,⟨0,y,x⟩,⟨-2,z,Z⟩⟩,
  ⟨1,true,false,.third,.third,⟨0,x,y⟩,⟨0,y,x⟩,⟨-2,z,Z⟩⟩,
  ⟨1,true,false,.fourth,.first,⟨0,x,y⟩,⟨0,y,x⟩,⟨-2,z,Z⟩⟩,
  ⟨1,true,true,.third,.fourth,⟨0,x,z⟩,⟨0,y,Y⟩,⟨-2,z,X⟩⟩,
  ⟨1,true,true,.fourth,.fourth,⟨0,x,z⟩,⟨0,y,Y⟩,⟨-2,z,X⟩⟩]
def anchors := same .first 0 false :: same .second 0 false :: same .third 0 false :: same .fourth 0 false :: joints
def near := same .first 0 true :: same .second 0 true :: same .third 0 true :: same .fourth 0 true :: anchors
def Row.size (w : Row) := (w.d.natAbs + 2)^2
def size (s : S) := s.a.size + s.b.size + s.c.size
/-- Squared cubic inequality in doubled spatial coordinates. In cell widths
the left side uses Σ (1 + |d/2|)², so the cubic cost scales by eight. -/
def leaf (p q : ℕ) (s : S) : Bool :=
  decide (size s ^ 3 * q^2 ≤ (8*p*(s.g.natAbs-1))^2)
def all8 (f : Fin 8 → Bool) :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7
def refineAll (s : S) (f : S → Bool) :=
  all8 fun i => all8 fun j => f (down s i j)
def test (p q : ℕ) : ℕ → S → Bool
  | 0, s => leaf p q s
  | n+1, s => leaf p q s || refineAll s (test p q n)
def check (p q depth : ℕ) (s : S) : Bool :=
  if s.g.natAbs ≤ 1 then decide (orient (if s.g < 0 then flip s else s) ∈ near)
  else test p q depth s
/-- Test all ordinary and cyclic pairs directly, including both directions.
Top gap zero handles interior edges and top gap one handles the closing edge.
At small gaps normalize back to the eight equal-cell cases or nineteen junctions. -/
def cert (p q depth : ℕ) :=
  anchors.all (fun s => refineAll s (check p q depth)) &&
  refineAll (base 0 false) (check p q depth) && refineAll (base 1 false) (check p q depth)

end FrameThree
end Arxiv.«2603.22010»

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Arxiv.«2603.22010».FrameThree
noncomputable section
abbrev U := Set.Icc (0 : ℝ) 1
abbrev D := Set.Icc (-1 : ℝ) 1
abbrev P := V D
def val (u : P) : V ℝ := ⟨u.a,u.b,u.c⟩
def coord (u : P) (k : A) := act Neg.neg (val u) k
def opposite (u : D) : D := ⟨-u.val, by
  obtain ⟨ha,hb⟩ := u.property
  exact ⟨by linarith, by linarith⟩⟩

def Fits (u : P) (k : Child) (v : P) : Prop :=
  2*(u.a : ℝ) = (k.off.a : ℝ) + coord v k.perm.a ∧
  2*(u.b : ℝ) = (k.off.b : ℝ) + coord v k.perm.b ∧
  2*(u.c : ℝ) = (k.off.c : ℝ) + coord v k.perm.c

lemma halve (u : D) : (∃ v : D, 2*(u : ℝ) = -1 + (v : ℝ)) ∨
    (∃ v : D, 2*(u : ℝ) = 1 + (v : ℝ)) := by
  obtain ⟨ha,hb⟩ := u.property
  rcases le_total (u : ℝ) 0 with h|h
  · exact Or.inl ⟨⟨2*u.val+1, by constructor <;> linarith⟩, by dsimp; ring⟩
  · exact Or.inr ⟨⟨2*u.val-1, by constructor <;> linarith⟩, by dsimp; ring⟩

lemma cover (top : Mode) (u : P) : ∃ i : Fin 8, ∃ v : P, Fits u (rule top i) v := by
  rcases halve u.a with ⟨a,ha⟩|⟨a,ha⟩ <;>
    rcases halve u.b with ⟨b,hb⟩|⟨b,hb⟩ <;>
    rcases halve u.c with ⟨c,hc⟩|⟨c,hc⟩
  · cases top
    · refine ⟨0,⟨opposite b,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨0,⟨opposite b,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨0,⟨opposite b,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨0,⟨opposite b,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨5,⟨opposite c,opposite b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
  · cases top
    · refine ⟨7,⟨c,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨5,⟨c,opposite b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨7,⟨c,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨5,⟨c,opposite b,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨2,⟨opposite b,c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
  · cases top
    · refine ⟨3,⟨b,opposite c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨7,⟨b,opposite c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨3,⟨opposite a,opposite b,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨7,⟨b,opposite c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨4,⟨opposite c,a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
  · cases top
    · refine ⟨4,⟨b,c,opposite a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨6,⟨b,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨4,⟨opposite a,opposite b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨6,⟨b,opposite a,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨3,⟨opposite a,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
  · cases top
    · refine ⟨1,⟨a,c,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨1,⟨a,c,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨1,⟨opposite c,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨1,⟨opposite c,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨6,⟨opposite c,opposite b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
  · cases top
    · refine ⟨6,⟨opposite b,c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨4,⟨a,opposite c,opposite b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨6,⟨opposite b,c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨4,⟨opposite b,c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨1,⟨opposite b,c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
  · cases top
    · refine ⟨2,⟨b,opposite c,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨2,⟨a,b,opposite c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨2,⟨opposite c,b,a⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨2,⟨opposite c,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨7,⟨opposite c,opposite a,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
  · cases top
    · refine ⟨5,⟨a,opposite c,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨3,⟨a,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨5,⟨a,opposite c,b⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨3,⟨a,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]
    · refine ⟨0,⟨a,b,c⟩,?_⟩
      norm_num [Fits,rule,coord,act,val,opposite,ha,hb,hc]

def ix (top : Mode) (u : P) := (cover top u).choose
def tailP (top : Mode) (u : P) := (cover top u).choose_spec.choose
lemma fits (top : Mode) (u : P) :
    Fits u (rule top (ix top u)) (tailP top u) := (cover top u).choose_spec.choose_spec

abbrev Times := Mode → Bool → P → U
def advance (f : Times) (top : Mode) (r : Bool) (u : P) : U :=
  let i := ix top u
  let t := f (rule top i).mode (nextRev r (rule top i)) (tailP top u)
  ⟨((digit r i : ℝ) + t.val)/8, by
    have hd : digit r i ≤ 7 := by unfold digit; split <;> omega
    have he : (digit r i : ℝ) ≤ 7 := by exact_mod_cast hd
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
      (show (f _ _ _).val ≤ (g _ _ _).val from h (rule top (ix top u)).mode
        (nextRev r (rule top (ix top u))) (tailP top u))) (by norm_num)

def time (top : Mode) (r : Bool) (u : P) : ℝ := (clock.lfp top r u).val
lemma time_mem (top : Mode) (r : Bool) (u : P) : time top r u ∈ Set.Icc (0 : ℝ) 1 :=
  (clock.lfp top r u).property
lemma time_eq (top : Mode) (r : Bool) (u : P) :
    8 * time top r u = (digit r (ix top u) : ℝ) +
      time (rule top (ix top u)).mode (nextRev r (rule top (ix top u))) (tailP top u) := by
  have h := congrArg (fun f : Times => (f top r u).val) clock.map_lfp
  change ((digit r (ix top u) : ℝ) +
      time (rule top (ix top u)).mode (nextRev r (rule top (ix top u))) (tailP top u))/8 = time top r u at h
  linarith
end
end Arxiv.«2603.22010».FrameThree

namespace Arxiv.«2603.22010».FrameThree
noncomputable section
/-- Symmetrizing the two clocks makes reversal exact by algebra. -/
def τ (t : Mode) (r : Bool) (u : P) := (time t r u + 1 - time t (!r) u)/2
lemma τ_mem (t : Mode) (r : Bool) (u : P) : τ t r u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold τ
  obtain ⟨h,j⟩ := time_mem t r u
  obtain ⟨a,b⟩ := time_mem t (!r) u
  constructor <;> linarith

lemma τ_eq (t : Mode) (r : Bool) (u : P) :
    8 * τ t r u = (digit r (ix t u) : ℝ) +
      τ (rule t (ix t u)).mode (nextRev r (rule t (ix t u))) (tailP t u) := by
  have he : (digit r (ix t u) : ℝ) + digit (!r) (ix t u) = 7 := by
    exact_mod_cast (show digit r (ix t u) + digit (!r) (ix t u) = 7 by
      cases r <;> simp [digit] <;> omega)
  have hn : nextRev (!r) (rule t (ix t u)) = !nextRev r (rule t (ix t u)) := by
    unfold nextRev
    cases r <;> cases (rule t (ix t u)).rev <;> rfl
  have h := time_eq t (!r) u
  rw [hn] at h
  unfold τ
  linarith only [he,h,time_eq t r u]
end
end Arxiv.«2603.22010».FrameThree

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Arxiv.«2603.22010».FrameThree
noncomputable section

def Row.eval (w : Row) (u v : P) : ℝ := (w.d : ℝ) + coord v w.r - coord u w.l
def norm2 (s : S) (u v : P) :=
  s.a.eval u v ^ 2 + s.b.eval u v ^ 2 + s.c.eval u v ^ 2
def cost (s : S) (u v : P) := (√(norm2 s u v)) ^ 3
def gap (s : S) (u v : P) := |(s.g : ℝ) + τ s.mr s.r v - τ s.ml s.l u|
/-- The error e is in local cubic units and contracts by eight per step. -/
def Safe (p q : ℕ) (e : ℝ) (s : S) :=
  ∀ u v, cost s u v * q ≤ 8 * (p : ℝ) * gap s u v + e

lemma coord_neg (u : P) (k : A) : coord u (neg k) = -coord u k := by
  cases k <;> simp [coord,neg,act]
lemma coord_bound (u : P) (k : A) : |coord u k| ≤ 1 := by
  have ha := abs_le.mpr u.a.property
  have hb := abs_le.mpr u.b.property
  have hc := abs_le.mpr u.c.property
  cases k <;> simp [coord,act,val,ha,hb,hc]

lemma coord_down (u v : P) (w : Child) (h : Fits u w v) (k : A) :
    ((act Neg.neg w.off k : ℤ) : ℝ) + coord v (act neg w.perm k) = 2 * coord u k := by
  obtain ⟨ha,hb,hc⟩ := h
  cases k <;> simp only [act,coord_neg,Int.cast_neg] <;>
    simp only [coord,val,act] at * <;> linarith

lemma row_down (u v : P) (t t' : Mode) (w : Row) :
    (w.down (rule t (ix t u)) (rule t' (ix t' v))).eval (tailP t u) (tailP t' v)
      = 2 * w.eval u v := by
  simp only [Row.eval,Row.down]
  push_cast
  linarith only [coord_down _ _ _ (fits t u) w.l,coord_down _ _ _ (fits t' v) w.r]

lemma cost_down (u v : P) (s : S) :
    cost (down s (ix s.ml u) (ix s.mr v)) (tailP s.ml u) (tailP s.mr v) = 8 * cost s u v := by
  have h : norm2 (down s (ix s.ml u) (ix s.mr v)) (tailP s.ml u) (tailP s.mr v) =
      2^2 * norm2 s u v := by
    simp only [norm2,down,row_down]
    ring
  unfold cost
  rw [h,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma gap_down (u v : P) (s : S) :
    gap (down s (ix s.ml u) (ix s.mr v)) (tailP s.ml u) (tailP s.mr v) = 8 * gap s u v := by
  unfold gap
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 8), ← abs_mul]
  congr 1
  simp only [down]
  push_cast
  linarith only [τ_eq s.ml s.l u,τ_eq s.mr s.r v]

lemma all8_elim {f : Fin 8 → Bool} (h : all8 f = true) (i : Fin 8) : f i = true := by
  simp only [all8,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,j⟩ := h
  fin_cases i <;> assumption

lemma subdivide {p q : ℕ} {e : ℝ} {s : S} {f : S → Bool}
    (h : refineAll s f = true) (hs : ∀ z, f z = true → Safe p q e z) :
    Safe p q (e / 8) s := by
  intro u v
  have hw := hs _ (all8_elim (all8_elim h (ix s.ml u)) (ix s.mr v)) (tailP s.ml u) (tailP s.mr v)
  rw [cost_down,gap_down] at hw
  linarith only [hw]

lemma row_pos (w : Row) (u v : P) : (w.pos.eval u v)^2 = (w.eval u v)^2 := by
  unfold Row.pos
  split <;> simp only [Row.eval,Int.cast_neg,coord_neg] <;> ring

lemma norm_orient (s : S) (u v : P) : norm2 (orient s) u v = norm2 s u v := by
  unfold orient
  dsimp only
  split_ifs <;> simp only [norm2,row_pos] <;> ring

lemma safe_orient {p q : ℕ} {e : ℝ} {s : S} (h : Safe p q e (orient s)) :
    Safe p q e s := by
  intro u v
  have hw := h u v
  have hg : gap (orient s) u v = gap s u v := by
    unfold orient
    dsimp only
    split_ifs <;> rfl
  unfold cost at *
  rwa [norm_orient,hg] at hw

lemma safe_flip {p q : ℕ} {e : ℝ} {s : S} (h : Safe p q e (flip s)) :
    Safe p q e s := by
  intro u v
  have hw := h v u
  have hg : gap (flip s) v u = gap s u v := by
    simp only [gap,flip,Int.cast_neg]
    rw [← abs_neg ((s.g : ℝ) + _ - _)]
    congr 1
    ring
  have hn : norm2 (flip s) v u = norm2 s u v := by
    simp only [norm2,flip,Row.flip,Row.eval,Int.cast_neg]
    ring
  unfold cost at *
  rwa [hn,hg] at hw

lemma safe_reverse (m : Mode) {p q : ℕ} {e : ℝ} (h : Safe p q e (same m 0 false)) :
    Safe p q e (same m 0 true) := by
  intro u v
  have hg : gap (same m 0 true) u v = gap (same m 0 false) u v := by
    simp only [gap,same,τ,Bool.not_true,Bool.not_false,Int.cast_zero]
    rw [← abs_neg (0 + (time m false v + 1 - time m true v) / 2 - _)]
    congr 1
    ring
  rw [hg]
  exact h u v
end
end Arxiv.«2603.22010».FrameThree

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Arxiv.«2603.22010».FrameThree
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

lemma cost_sq_le (s : S) (u v : P) : cost s u v ^ 2 ≤ (size s : ℝ)^3 := by
  have hp : 0 ≤ norm2 s u v := by unfold norm2; positivity
  unfold cost
  rw [← pow_mul,mul_comm (3 : ℕ),pow_mul,Real.sq_sqrt hp]
  apply pow_le_pow_left₀ hp
  unfold norm2 size
  push_cast
  exact add_le_add (add_le_add (row_bound _ _ _) (row_bound _ _ _)) (row_bound _ _ _)

lemma gap_bound (s : S) (u v : P) :
    ((s.g.natAbs - 1 : ℕ) : ℝ) ≤ gap s u v := by
  by_cases h : 1 ≤ s.g.natAbs
  · rw [Nat.cast_sub h,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs]
    have hu := τ_mem s.ml s.l u
    have hv := τ_mem s.mr s.r v
    unfold gap
    have he : |τ s.ml s.l u - τ s.mr s.r v| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hu.2,hv.1],by linarith [hv.2,hu.1]⟩
    rw [show (s.g : ℝ) + τ s.mr s.r v - τ s.ml s.l u =
      (s.g : ℝ) - (τ s.ml s.l u - τ s.mr s.r v) by ring]
    exact (sub_le_sub_left he _).trans (abs_sub_abs_le_abs_sub _ _)
  · rw [Nat.sub_eq_zero_of_le (by omega : s.g.natAbs ≤ 1),Nat.cast_zero]
    exact abs_nonneg _

lemma leaf_sound {p q : ℕ} {s : S} (h : leaf p q s = true) : Safe p q 0 s := by
  intro u v
  have hh := of_decide_eq_true h
  have hc : (size s : ℝ)^3 * (q : ℝ)^2 ≤
      (8 * (p : ℝ) * ((s.g.natAbs - 1 : ℕ) : ℝ))^2 := by exact_mod_cast hh
  rw [add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_bound s u v) (by positivity :
    (0 : ℝ) ≤ 8 * p))
  apply (sq_le_sq₀ (by unfold cost; positivity) (by positivity)).mp
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (cost_sq_le s u v) (sq_nonneg _)).trans hc

lemma test_sound (p q n : ℕ) (s : S) (h : test p q n s = true) : Safe p q 0 s := by
  induction n generalizing s with
  | zero => exact leaf_sound h
  | succ n ih =>
    rw [test,Bool.or_eq_true] at h
    rcases h with h|h
    · exact leaf_sound h
    · simpa only [zero_div] using subdivide h ih

def Ordinary (p q : ℕ) (e : ℝ) :=
  ∀ s ∈ anchors, Safe p q e s

lemma check_sound {p q depth : ℕ} {e : ℝ} (he : 0 ≤ e) (hs : Ordinary p q e)
    (s : S) (h : check p q depth s = true) : Safe p q e s := by
  unfold check at h
  split at h
  · have hn : ∀ z ∈ near, Safe p q e z := by
      intro z hz
      simp only [near,List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | rfl | hz
      · exact safe_reverse .first (hs _ (by simp [anchors]))
      · exact safe_reverse .second (hs _ (by simp [anchors]))
      · exact safe_reverse .third (hs _ (by simp [anchors]))
      · exact safe_reverse .fourth (hs _ (by simp [anchors]))
      · exact hs _ hz
    have hh := safe_orient (hn _ (of_decide_eq_true h))
    split at hh
    · exact safe_flip hh
    · exact hh
  · intro u v
    exact (test_sound p q depth s h u v).trans (add_le_add le_rfl he)

lemma start_bound (p q : ℕ) : Ordinary p q (128 * q) := by
  have hc : anchors.all (fun s => decide (size s ≤ 24)) = true := by decide +kernel
  intro s hs u v
  have hh : size s ≤ 24 := of_decide_eq_true (List.all_eq_true.mp hc s hs)
  have he : (size s : ℝ) ≤ 24 := by exact_mod_cast hh
  have hw : cost s u v ≤ 128 := by
    apply (sq_le_sq₀ (by unfold cost; positivity) (by norm_num)).mp
    exact (cost_sq_le s u v).trans ((pow_le_pow_left₀ (by positivity) he 3).trans (by norm_num))
  exact (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg q)).trans
    (le_add_of_nonneg_left (by unfold gap; positivity))

/-- The finite junction invariant initially holds with a uniform error.
Iterating it makes the error arbitrarily small, including at equal times. -/
lemma ordinary_bound {p q depth : ℕ} (hc : cert p q depth = true) : Ordinary p q 0 := by
  have hi (n : ℕ) : Ordinary p q (128 * (q : ℝ) * (1/8 : ℝ)^n) := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using start_bound p q
    | succ n ih =>
      intro s hs
      simp only [cert,Bool.and_eq_true] at hc
      have hh := subdivide (List.all_eq_true.mp hc.1.1 s hs) (check_sound (by positivity) ih)
      rw [show 128 * (q : ℝ) * (1/8 : ℝ)^(n+1) =
        128 * (q : ℝ) * (1/8 : ℝ)^n / 8 by rw [pow_succ]; ring]
      exact hh
  intro s hs u v
  by_contra! h
  let d := cost s u v * q - 8 * (p : ℝ) * gap s u v
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hd (by positivity : (0 : ℝ) < 128 * q + 1)) (by norm_num : (1/8 : ℝ) < 1)
  have hw := (lt_div_iff₀ (by positivity : (0 : ℝ) < 128 * q + 1)).mp hn
  unfold d at hw
  linarith only [hw,hi n s hs u v,show (0 : ℝ) ≤ (1/8 : ℝ)^n by positivity]

lemma cyclic_bound {p q depth : ℕ} (hc : cert p q depth = true) (g : ℤ) (hg : g = 0 ∨ g = 1) :
    Safe p q 0 (base g false) := by
  have ho := check_sound (depth := depth) le_rfl (ordinary_bound hc)
  simp only [cert,Bool.and_eq_true] at hc
  rcases hg with rfl | rfl
  · simpa only [zero_div] using subdivide hc.1.2 ho
  · simpa only [zero_div] using subdivide hc.2 ho
end
end Arxiv.«2603.22010».FrameThree

set_option maxHeartbeats 100000000
set_option maxRecDepth 32000
namespace Arxiv.«2603.22010».FrameThree
theorem certificate : cert 169369519 10000000 12 = true := by decide +kernel
end Arxiv.«2603.22010».FrameThree

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Arxiv.«2603.22010»
namespace FrameThree
noncomputable section

abbrev Pt := Fin 3 → ℝ
def center (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : D :=
  ⟨2*x-1, by obtain ⟨a,b⟩ := hx; constructor <;> linarith⟩
def cube (x : Pt) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : P :=
  ⟨center (x 0) (hx 0),center (x 1) (hx 1),center (x 2) (hx 2)⟩
def length3 (x y : Pt) := (√(∑ j, (x j - y j)^2))^3

lemma rescale (g : ℤ) (x y : Pt) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    cost (base g false) (cube x hx) (cube y hy) = 8 * length3 x y := by
  have h : norm2 (base g false) (cube x hx) (cube y hy) =
      2^2 * (∑ j, (x j - y j)^2) := by
    simp [Fin.sum_univ_three,norm2,base,same,Row.eval,coord,act,val,cube,center]
    ring
  unfold cost length3
  rw [h,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Sorting yields nonnegative forward gaps. The last rotation adds one
and every time appears once with each sign in the sum. -/
lemma sorted_tour {p q depth : ℕ} (hc : cert p q depth = true) (hq : 0 < q) {n : ℕ} (x : Fin n → Pt)
    (hx : ∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1)
    (hm : Monotone (fun i => τ .root false (cube (x i) (hx i)))) :
    tourSum 3 x ≤ (p : ℝ) / q := by
  cases n with
  | zero =>
    simp only [tourSum,Finset.univ_eq_empty,Finset.sum_empty]
    positivity
  | succ n =>
    let t := fun i => τ .root false (cube (x i) (hx i))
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
        length3 (x i) (x (R i)) * q ≤ (p : ℝ) * ((g i : ℝ) + t (R i) - t i) := by
      have hi : g i = 0 ∨ g i = 1 := by unfold g; split <;> simp
      have hh := cyclic_bound hc (g i) hi (cube (x i) (hx i)) (cube (x (R i)) (hx (R i)))
      rw [rescale,add_zero] at hh
      change 8 * length3 (x i) (x (R i)) * q ≤
        8 * (p : ℝ) * |(g i : ℝ) + t (R i) - t i| at hh
      rw [abs_of_nonneg (hgap i)] at hh
      linarith only [hh]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    have hg : ∑ i, (g i : ℝ) = 1 := by simp [g]
    rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      hg,Equiv.sum_comp R t,add_sub_cancel_right,mul_one] at hsum
    exact (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr hsum

theorem tour_of_cert {p q depth : ℕ} (hc : cert p q depth = true) (hq : 0 < q)
    (X : Finset (Fin 3 → ℝ)) (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : Fin X.card ≃ X, tourSum 3 (fun i => (σ i).1) ≤ (p : ℝ) / q := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let t := fun i => τ .root false (cube (e i).val (hX _ (e i).property))
  let σ := (Tuple.sort t).trans e
  exact ⟨σ,sorted_tour hc hq (fun i => (σ i).val)
    (fun i => hX _ (σ i).property) (Tuple.monotone_sort t)⟩
end
end FrameThree

/-- The cyclic FrameThree construction bounds the cubic cost for every finite cloud. -/
theorem bollobas_meir_three_bound_16_937 (X : Finset (Fin 3 → ℝ))
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : Fin X.card ≃ X, tourSum 3 (fun i => (σ i).1) ≤ (169369519 : ℝ) / 10000000 := by
  simpa only [Nat.cast_ofNat] using FrameThree.tour_of_cert FrameThree.certificate (by decide) X hX

end Arxiv.«2603.22010»
