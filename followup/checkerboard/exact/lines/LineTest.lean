import Cubics

/-! A finite certificate for the four projections of straight segments.
Coordinates have denominator 90, masses and signed fluxes have denominator D.
A successful balance test compares all projected endpoint coefficients.
The real-variable interpretation is in LineIntegral.lean. -/

namespace Board.Lines

structure Link where
  a : Vertex
  b : Vertex
  mass : Z
  fx : Z
  fy : Z
  fs : Z
  fd : Z
  deriving Repr

structure View where
  coord : Vertex → Z
  flux : Link → Z

def X : View := ⟨Vertex.u, Link.fx⟩
def Y : View := ⟨Vertex.v, Link.fy⟩
def S : View := ⟨fun p => p.u.plus p.v, Link.fs⟩
def T : View := ⟨fun p => p.u.sub p.v, Link.fd⟩

def exactFlux (v : View) (e : Link) : Prop :=
  ((v.coord e.b).sub (v.coord e.a)).mul (v.flux e) = e.mass.mul (.of 90)
instance (v : View) (e : Link) : Decidable (exactFlux v e) := by
  unfold exactFlux
  infer_instance

def admissible (e : Link) : Prop :=
  0 < e.mass.lower ∧ inside e.a ∧ inside e.b ∧
  exactFlux X e ∧ exactFlux Y e ∧ exactFlux S e ∧ exactFlux T e
instance (e : Link) : Decidable (admissible e) := by
  unfold admissible
  infer_instance

def tally : List Link → Z
  | [] => .of 0
  | e :: es => e.mass.plus (tally es)

-- Use the same tag 3 as the targets in Cubics throughout.
def moves (v : View) (e : Link) : Bag :=
  [⟨3, v.coord e.b, v.flux e⟩, ⟨3, v.coord e.a, (v.flux e).neg⟩]

def run (v : View) : List Link → Bag → Bag
  | [], b => b
  | e :: es, b => merge (moves v e) (run v es b)

structure Certificate (es : List Link) (D : Int) : Prop where
  den : 0 < D
  valid : es.all (fun e => decide (admissible e)) = true
  one : tally es = Z.of D
  first : empty (run X es (axial D)) = true
  second : empty (run Y es (axial D)) = true
  both : empty (run S es (run T es (pooled D))) = true

end Board.Lines
