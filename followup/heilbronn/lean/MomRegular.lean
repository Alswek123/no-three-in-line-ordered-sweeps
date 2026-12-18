import Mathlib.Data.Finset.Basic
namespace Heil.Mom
open Finset
variable {V : Type*}

def regular (close : V → V → Prop) (v : V) (S : Finset V) (p : V × V) : Prop :=
  ¬close p.1 p.2 ∧ ¬close p.1 v ∧ ¬close p.2 v ∧ ∀ w ∈ S, ¬close p.1 w ∧ ¬close p.2 w

def separated (close : V → V → Prop) (v : V) (S : Finset V) : Prop :=
  (∀ u ∈ S, ¬close u v) ∧ ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ¬close u w

end Heil.Mom
