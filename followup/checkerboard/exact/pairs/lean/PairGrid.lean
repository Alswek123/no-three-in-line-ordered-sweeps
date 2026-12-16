import PairDivide

/-! A support pattern. An Aff is the integer form m + aA + bB + cC + dD.
Its physical coordinate is obtained by division by 2*k. The two diagonal
channels can use different additive constants for the primitive. -/
namespace PairTest

structure Aff where
  m : Int
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Aff.add (p q : Aff) : Aff := ⟨p.m+q.m,p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def Aff.sub (p q : Aff) : Aff := ⟨p.m-q.m,p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩
def Aff.atBox (e : Ends Box) (p : Aff) : Box :=
  plus (times p.m (box H)) (plus (times p.a e.a) (plus (times p.b e.b)
    (plus (times p.c e.c) (times p.d e.d))))

inductive Channel where
  | x | y | right | left
  deriving DecidableEq, Repr

structure Key where
  ch : Channel
  loc : Aff
  deriving DecidableEq, Repr

structure Edge where
  x : Aff
  y : Aff
  X : Aff
  Y : Aff
  s : Bool
  d : Bool
  deriving Repr

def side (b : Bool) : Channel := if b then .left else .right

inductive Rate where
  | step | one | vertical | third | diff | sum
  deriving DecidableEq, Repr

structure Move where
  ch : Channel
  src : Aff
  dst : Aff
  rate : Rate
  deriving Repr

def Edge.moves (p : Edge) : List Move :=
  [⟨.x,p.x,p.X,.step⟩, ⟨.y,p.y,p.Y,.step⟩,
   ⟨side p.s,p.x.add p.y,p.X.add p.Y,.step⟩,
   ⟨side p.d,p.x.sub p.y,p.X.sub p.Y,.step⟩]

structure Grid where
  k : Int
  patch : Bool
  j : Aff
  l : Aff
  keys : List Key
  edges : List Edge
  deriving Repr

def az : Aff := ⟨0,0,0,0,0⟩
def Grid.n (g : Grid) : Int := 2*g.k
def Grid.o (g : Grid) : Aff := ⟨g.n,0,0,0,0⟩
def Grid.a (g : Grid) : Aff := ⟨0,g.n,0,0,0⟩
def Grid.b (g : Grid) : Aff := ⟨0,0,g.n,0,0⟩
def Grid.c (g : Grid) : Aff := ⟨0,0,0,g.n,0⟩
def Grid.d (g : Grid) : Aff := ⟨0,0,0,0,g.n⟩
def Grid.t (g : Grid) : Aff := ⟨0,-g.k,g.k,0,0⟩
def Grid.u (g : Grid) : Aff := (g.o.add g.a).sub g.t
def Grid.v (g : Grid) : Aff := g.u.sub g.c
def Grid.two (g : Grid) := g.t.add g.t
def Grid.x0 (g : Grid) := if g.patch then g.u.add g.two else az
def Grid.y1 (g : Grid) := if g.patch then g.o.sub g.two else g.o

def Grid.goal (g : Grid) : List Move :=
  let p := g.o.add g.u
  if g.patch then
    [⟨.x,g.x0,g.o,.one⟩,⟨.y,az,g.y1,.one⟩,⟨.y,az,g.v,.vertical⟩,
     ⟨.right,g.c,g.d,.one⟩,⟨.right,p.sub g.two,p.add g.t,.third⟩,
     ⟨.right,p.sub g.t,p.add g.two,.third⟩,⟨.right,g.c,az,.diff⟩,
     ⟨.right,az,g.u.add g.v,.sum⟩]
  else
    [⟨.x,g.x0,g.o,.one⟩,⟨.y,az,g.y1,.one⟩,⟨.left,g.a,g.b,.one⟩,⟨.right,g.c,g.d,.one⟩]

def Grid.omitted (g : Grid) : List Key :=
  [⟨.x,g.x0⟩,⟨.y,az⟩,⟨.y,g.y1⟩,⟨.left,g.a⟩,⟨.right,g.c⟩,
   ⟨.right,g.j⟩,⟨.right,g.l⟩,⟨.right,g.d⟩]

def Grid.covers (g : Grid) (m : Move) : Prop :=
  (Key.mk m.ch m.src ∈ g.keys ∨ Key.mk m.ch m.src ∈ g.omitted) ∧
  (Key.mk m.ch m.dst ∈ g.keys ∨ Key.mk m.ch m.dst ∈ g.omitted)
instance (g : Grid) (m : Move) : Decidable (g.covers m) := by unfold Grid.covers; infer_instance

def Grid.ok (g : Grid) : Bool :=
  decide (0 < g.k ∧ g.keys.length = g.edges.length ∧
    g.edges.length + (if g.patch then 3 else 0) ≤ 30) &&
  g.goal.all (fun m => decide (g.covers m)) &&
  g.edges.all (fun x => x.moves.all fun m => decide (g.covers m))

def Band.ub (s : Band) := minus (plus (box H) (ends s).a) s.t
def Band.vb (s : Band) := minus s.ub (ends s).c

def Move.gain (s : Band) (m : Move) : Box :=
  match m.rate with
  | .step => ratio (box H) ((m.dst.sub m.src).atBox (ends s))
  | .one => box H
  | .vertical => neg (ratio s.ub s.vb)
  | .third => neg (ratio (box H) (box (3*H)))
  | .diff => neg (ratio s.ub (neg (ends s).c))
  | .sum => neg (ratio s.ub (plus s.ub s.vb))

def Move.arm (g : Grid) (s : Band) (m : Move) : Arm :=
  ⟨g.keys.idxOf ⟨m.ch,m.src⟩,g.keys.idxOf ⟨m.ch,m.dst⟩,m.gain s⟩

def Move.regular (s : Band) (m : Move) : Bool :=
  decide (0 < low ((m.dst.sub m.src).atBox (ends s)))

def positive (x : Box) := decide (ia x.b + x.r < x.a)
def Grid.regular (g : Grid) (s : Band) : Bool :=
  positive ((g.j.sub g.c).atBox (ends s)) &&
  positive ((g.l.sub g.j).atBox (ends s)) &&
  positive ((g.d.sub g.l).atBox (ends s)) &&
  positive (g.y1.atBox (ends s)) &&
  (if g.patch then decide (0 < low s.vb ∧ 0 < low (neg (ends s).c) ∧
      0 < low (plus s.ub s.vb) ∧ 100*(s.a+s.b) ≤ 12*P) else true) &&
  g.edges.all (fun x => x.moves.all (Move.regular s))

/- Each preconditioner row is a single integer. Each 17-digit block, read
from right to left, is one signed coefficient offset by 10^16. -/
structure Hint where
  w : Int
  r : Int
  row : Nat
  deriving Repr

def decode : Nat → Nat → List Int
  | 0, _ => []
  | n+1, z => (Int.ofNat (z % 100000000000000000) - 10000000000000000) ::
      decode n (z / 100000000000000000)

def Grid.item (g : Grid) (s : Band) (v : Edge) (u : Hint) : Item :=
  ⟨v.moves.map (Move.arm g s), u.w, u.r, decode g.keys.length u.row⟩

structure Panel where
  band : Band
  hints : List Hint
  deriving Repr

def Grid.items (g : Grid) (q : Panel) :=
  List.zipWith (g.item q.band) g.edges q.hints

def Grid.test (g : Grid) (q : Panel) : Bool :=
  q.band.check && g.regular q.band && decide (q.hints.length = g.edges.length) &&
    verify (g.items q) (g.goal.map (Move.arm g q.band))

def Panel.lo (q : Panel) := q.band.a-q.band.b
def Panel.hi (q : Panel) := q.band.a+q.band.b

def chain (g : Grid) : List Panel → Int → Int → Bool
  | [], l, h => decide (l=h)
  | q::qs, l, h => decide (q.lo=l) && g.test q && chain g qs q.hi h

end PairTest
