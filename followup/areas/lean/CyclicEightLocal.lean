import CyclicProblem

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


namespace Eight
abbrev Pt := ZMod 8 × ZMod 8

def base0 : Pt := (0,0)
def base1 : Pt := (2,0)
def base2 : Pt := (0,2)
def allowed (x : Pt) := det base0 base1 x ≠ 0 ∧ det base0 base2 x ≠ 0 ∧ det base1 base2 x ≠ 0
def pair (x y : Pt) := det base0 x y ≠ 0 ∧ det base1 x y ≠ 0 ∧ det base2 x y ≠ 0

def color (x : Pt) : Fin 3 := if x.1.val % 2 = 0 then 0 else if x.2.val % 2 = 0 then 1 else 2

def target (x y : Pt) : Fin 3 :=
  if det x y (0,1) ≠ 0 then 0 else if det x y (1,0) ≠ 0 then 1 else 2


def active (x : Pt) : Prop := x.1.val%2 ≠ 0 ∨ x.2.val%2 ≠ 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem one_idle :
    ∀ x : Pt, allowed x → ¬ active x → ∀ y : Pt, allowed y → pair x y → active y := by
  unfold active allowed pair
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem local_rule :
    ∀ x : Pt, allowed x → active x → ∀ y : Pt, allowed y → active y → color x = color y →
    pair x y → ∀ z : Pt, allowed z → active z → det x y z ≠ 0 →
      color z = target x y ∧ color z ≠ color x := by
  unfold active allowed pair
  decide +kernel

end Eight

end CyclicTriples
