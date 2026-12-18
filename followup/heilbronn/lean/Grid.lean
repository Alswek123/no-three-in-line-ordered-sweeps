import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Heil
open Finset
open scoped Classical
noncomputable section
-- Coordinates, determinant and sweep order as in ArcColour.ArcBoard / ArcPairs.
abbrev Site (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

def area (i j k : Site n) : ℤ :=
  (↑j.1.val - (i.1.val : ℤ)) * (↑k.2.val - (i.2.val : ℤ)) -
  (↑j.2.val - (i.2.val : ℤ)) * (↑k.1.val - (i.1.val : ℤ))

def Before (i j : Site n) : Prop :=
  i.1.val < j.1.val ∨ (i.1.val = j.1.val ∧ i.2.val < j.2.val)

def badPairs (B : ℕ) (v : Site n) : Finset (Site n × Site n) :=
  univ.filter fun p => Before p.1 p.2 ∧ Before p.2 v ∧ (area p.1 p.2 v).natAbs ≤ B

def line (i j : Site n) : Finset (Site n) := univ.filter fun k => area i j k = 0

def gap (x y : ℕ) := x - y + (y - x)
def dist (i j : Site n) : ℕ :=
  max (gap i.1.val j.1.val) (gap i.2.val j.2.val)

def height (i j : Site n) : ℕ :=
  dist i j / Nat.gcd (gap i.1.val j.1.val) (gap i.2.val j.2.val)

end
end Heil

