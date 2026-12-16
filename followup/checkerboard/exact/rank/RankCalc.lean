import Data
/-! All the arithmetic in this file is performed with integers. -/
namespace Board.Rank

def code (z : Z) : Nat := ((z.x + z.y*178 + z.z*178^2) % 10007).toNat

structure Step where
  c : Nat
  bc : Nat
  abc : Nat
  aabc : Nat

def run (a b c : Nat) : Nat → Step
  | 0 => ⟨1,1,1,1⟩
  | n+1 =>
    let u := run a b c n
    let x := c*u.c % 10007
    let y := (b*u.bc+x) % 10007
    let z := (a*u.abc+y) % 10007
    ⟨x,y,z,(a*u.aabc+z) % 10007⟩

def one (f : Vertex → Z) (t : Atom) (n : Nat) :=
  (run (code (f t.a)) (code (f t.b)) (code (f t.c)) n).aabc

inductive Mode where
  | x | y | both

abbrev Test := Mode × Nat

def tests : List Test :=
  (List.range 31).map (fun i => (.x,i)) ++
  (List.range 32).map (fun i => (.y,i+1)) ++
  (List.range 57).map (fun i => (.both,i+3))

def value (t : Atom) (s : Test) : Nat :=
  match s.1 with
  | .x => one Vertex.u t s.2
  | .y => one Vertex.v t s.2
  | .both => (one (fun p => p.u.plus p.v) t s.2 + one (fun p => p.u.sub p.v) t s.2) % 10007

def row (t : Atom) := tests.map (value t)

def inner : List Nat → List Nat → Nat
  | a::x, b::y => a*b + inner x y
  | _,_ => 0

def scan (v : List Nat) (i : Nat) : Nat → List (List Nat) → Bool
  | _,[] => true
  | j,x::xs =>
    decide (x.length = 120) && decide (inner v x % 10007 = if i=j then 1 else 0) &&
      scan v i (j+1) xs

def check (inverse : List (List Nat)) (t : Atom) (i : Nat) :=
  scan (row t) i 0 inverse

def block (inverse : List (List Nat)) : Nat → List Atom → Bool
  | _,[] => true
  | i,a::xs => check inverse a i && block inverse (i+1) xs

end Board.Rank
