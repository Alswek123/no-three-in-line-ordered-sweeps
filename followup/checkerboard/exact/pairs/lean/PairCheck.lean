import Std
/-! Finite part of the preconditioned linear feasibility test. All numbers
are integers. P scales the rows and the weight intervals. H scales values
of the affine enclosures, whose linear terms share one parameter. -/
namespace PairTest

def P : Int := 1000000000000
def H : Int := P*P

structure Box where
  a : Int
  b : Int
  r : Int
  deriving Repr

def box (k : Int) : Box := ⟨k,0,0⟩
def plus (x y : Box) : Box := ⟨x.a+y.a,x.b+y.b,x.r+y.r⟩
def neg (x : Box) : Box := ⟨-x.a,-x.b,x.r⟩
def minus (x y : Box) : Box := plus x (neg y)
def mag (x : Box) : Int := x.a.natAbs + (x.b.natAbs : Int) + x.r
def times (k : Int) (x : Box) : Box := ⟨k*x.a,k*x.b,(k.natAbs:Int)*x.r⟩

structure Arm where
  src : Nat
  dst : Nat
  gain : Box
  deriving Repr

structure Item where
  col : List Arm
  w : Int
  r : Int
  row : List Int
  deriving Repr

def valueAt (cs : List Int) (i : Nat) : Int := cs.getD i 0

def form (cs : List Int) : List Arm → Box
  | [] => box 0
  | u :: us =>
    plus (times (valueAt cs u.src - valueAt cs u.dst) u.gain) (form cs us)

def diag (i j : Nat) : Int := if i = j then H * P else 0

structure E where
  est : Box
  err : Int
  deriving Repr

def terms (i : Nat) (cs : List Int) : List Item → Nat → E
  | [], _ => ⟨box 0,0⟩
  | x :: xs, j =>
    let b := form cs x.col
    let t := terms i cs xs (j+1)
    ⟨plus (times x.w b) t.est, mag (minus b (box (diag i j))) * x.r + t.err⟩

def checkRow (xs : List Item) (rhs : List Arm) (i : Nat) (x : Item) : Bool :=
  let t := terms i x.row xs 0
  decide (x.row.length = xs.length ∧ 0 < x.r ∧ x.r < x.w ∧
    mag (minus t.est (times P (form x.row rhs))) + t.err < H*P*x.r)

def verify (xs : List Item) (rhs : List Arm) :=
  xs.zipIdx.all fun a => checkRow xs rhs a.2 a.1

end PairTest
