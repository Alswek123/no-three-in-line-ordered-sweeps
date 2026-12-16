import PairCheck

/-! All divisions below are accompanied by residual bounds. -/
namespace PairTest

def ia (x : Int) : Int := x.natAbs
def low (x : Box) : Int := ia x.a - ia x.b - x.r
def remNum (x y : Box) (u v : Int) : Int :=
  ia (H*x.a-y.a*u)+ia (H*x.b-y.a*v-y.b*u)+ia (y.b*v)+H*x.r+y.r*(ia u+ia v)
def ratio (x y : Box) : Box :=
  let a := (H*x.a) / y.a
  let b := (H*x.b-y.b*a) / y.a
  ⟨a,b,(remNum x y a b) / (low y) + 1⟩

structure Band where
  a : Int
  b : Int
  u : Int
  v : Int
  deriving Repr

-- The half-length is (a+b*z)/P and the centre separation is enclosed
-- by (u+v*z+e)/P, |e| bounded by the residual check.
def Band.t (s : Band) : Box := ⟨P*s.a,P*s.b,0⟩
def Band.gapLow (s : Band) : Int :=
  12*(s.a-s.b)*(P-s.a-s.b)*(s.u-ia s.v)
def Band.gapRem (s : Band) : Int :=
  let p := 12*s.a*(P-s.a)
  let q := 12*s.b*(P-2*s.a)
  let r := -12*s.b*s.b
  let f := s.u*s.u-H
  let g := 2*s.u*s.v
  let i := s.v*s.v
  ia (p*f-H*H)+ia (p*g+q*f)+ia (p*i+q*g+r*f)+ia (q*i+r*g)+ia (r*i)
def Band.error (s : Band) : Int := s.gapRem / s.gapLow + 1
def Band.check (s : Band) : Bool := decide
  (0 ≤ s.b ∧ s.b < s.a ∧ s.a+s.b < P ∧ ia s.v < s.u)

def pairProd (s : Band) (x y : Int) : Box :=
  ⟨x*s.u,x*s.v+y*s.u,ia x*s.error+ia y*(ia s.v+s.error)⟩

structure Ends (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving Repr

def half : Box := box 500000000000000000000000
def ends (s : Band) : Ends Box :=
  let u := minus half (pairProd s (P-s.a) (-s.b))
  let v := plus half (pairProd s s.a s.b)
  ⟨minus u s.t,plus u s.t,plus (minus v (box H)) s.t,minus (plus v (box H)) s.t⟩

end PairTest
