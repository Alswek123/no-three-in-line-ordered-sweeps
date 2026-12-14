import Std

/- Integer arithmetic in the basis 1, t, t² where t³ = 18 - 24t - 12t².
All exact divisions are verified by multiplication in split. -/
namespace Board

structure Z where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Z.of (n : Int) : Z := ⟨n,0,0⟩
def Z.plus (a b : Z) : Z := ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩
def Z.neg (a : Z) : Z := ⟨-a.x,-a.y,-a.z⟩
def Z.sub (a b : Z) : Z := a.plus b.neg
def Z.mul (a b : Z) : Z :=
  let p := a.y*b.z + a.z*b.y
  let q := a.z*b.z
  ⟨a.x*b.x+18*p-216*q, a.x*b.y+a.y*b.x-24*p+306*q,
    a.x*b.z+a.y*b.y+a.z*b.x-12*p+120*q⟩

def Z.quot (w a : Z) : Z :=
  let b := a.x-24*a.z
  let c := 306*a.z-24*a.y
  let d := a.y-12*a.z
  let e := a.x-12*a.y+120*a.z
  let u : Z := ⟨b*e-c*d, c*a.z-a.y*e, a.y*d-b*a.z⟩
  let den := (a.mul u).x
  let num := w.mul u
  ⟨num.x.tdiv den, num.y.tdiv den, num.z.tdiv den⟩

structure Vertex where
  u : Z
  v : Z
  deriving Repr

structure Atom where
  mass : Z
  a : Vertex
  b : Vertex
  c : Vertex
  deriving Repr

-- Tag 0 indicates an invalid division or a collapsed fourth-order knot.
structure Term where
  tag : Nat
  knot : Z
  wt : Z
  deriving Repr

abbrev Bag := List Term
def leaf (j : Nat) (a w : Z) : Bag := [⟨j,a,w⟩]
def split (w d : Z) (body : Z → Bag) : Bag :=
  let r := w.quot d
  if r.mul d = w then body r else leaf 0 d w

def two (w a b : Z) : Bag :=
  if a = b then leaf 2 a w
  else split w (a.sub b) fun r => leaf 1 a r ++ leaf 1 b r.neg

def three (w a b c : Z) : Bag :=
  if a = c then
    if a = b then leaf 3 a w
    else split w (a.sub b) fun r => two r a c ++ two r.neg b c
  else split w (a.sub c) fun r => two r a b ++ two r.neg b c

-- Four knots a, a, b, c. Vertex a is marked.
def four (w a b c : Z) : Bag :=
  if a = c then
    if a = b then leaf 0 a w
    else split w (a.sub b) fun r => three r a a c ++ three r.neg a b c
  else split w (a.sub c) fun r => three r a a b ++ three r.neg a b c

def put (u : Term) : Bag → Bag
  | [] => [u]
  | v :: vs =>
    if u.tag = v.tag ∧ u.knot = v.knot then
      ⟨v.tag, v.knot, u.wt.plus v.wt⟩ :: vs
    else v :: put u vs

def merge (xs ys : Bag) : Bag := xs.foldr put ys

def accumulate (f : Atom → Bag) : List Atom → Bag → Bag
  | [], b => b
  | a :: tail, b => merge (f a) (accumulate f tail b)

def clean (xs : Bag) : Bool := xs.all fun e => decide (e.tag ≠ 0)
def empty (xs : Bag) : Bool := xs.all fun e => decide (e.tag ≠ 0 ∧ e.wt = Z.of 0)

def proj (f : Vertex → Z) (t : Atom) : Bag := four t.mass (f t.a) (f t.b) (f t.c)
def diag (t : Atom) : Bag :=
  proj (fun p => p.u.plus p.v) t ++ proj (fun p => p.u.sub p.v) t

def l₁ : Z := ⟨-30,-45,-5⟩
def r₁ : Z := ⟨0,-15,0⟩
def l₂ : Z := ⟨0,15,0⟩
def r₂ : Z := ⟨150,-15,-5⟩

-- Negative of the target. D is 270 times the scale used here.
def target (d : Int) (l r : Z) : Bag := leaf 3 l (.of d) ++ leaf 3 r (.of (-d))
def axial (d : Int) := target d (.of 0) (.of 90)
def pooled (d : Int) := target d l₁ r₁ ++ target d l₂ r₂

def massSum : List Atom → Z
  | [] => Z.of 0
  | t::ts => t.mass.plus (massSum ts)

-- The interval encloses the positive root of t^3+12t^2+24t-18.
def B : Int := 1000000000000000000
def L : Int := 576092348505451847
def H : Int := L + 1

def Z.lower (a : Z) : Int :=
  a.x*B*B + min (a.y*L*B) (a.y*H*B) + min (a.z*L*L) (a.z*H*H)

def inside (p : Vertex) : Prop :=
  0 ≤ p.u.lower ∧ 0 ≤ p.v.lower ∧ 0 ≤ ((Z.of 90).sub p.u).lower ∧
  0 ≤ ((Z.of 90).sub p.v).lower
instance (p : Vertex) : Decidable (inside p) := by unfold inside; infer_instance
def det (t : Atom) : Z :=
  (((t.b.u.sub t.a.u).mul (t.c.v.sub t.a.v))).sub
    ((t.c.u.sub t.a.u).mul (t.b.v.sub t.a.v))
def good (t : Atom) : Prop :=
  0 < t.mass.lower ∧ inside t.a ∧ inside t.b ∧ inside t.c ∧
  (0 < (det t).lower ∨ 0 < (det t).neg.lower)
instance (t : Atom) : Decidable (good t) := by unfold good; infer_instance

end Board
