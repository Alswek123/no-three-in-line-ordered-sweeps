import Mathlib.RingTheory.IntegralDomain
import AxisExternal

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}
variable {d j k u v w n y h a b c e : ℕ}

variable {T : Finset F} {s t z : F}

def chooseLog (F : Type*) [Field F] [Fintype F] :
    Multiplicative (ZMod (Fintype.card F-1)) ≃* Fˣ :=
  mulEquivOfCyclicCardEq (by
    change Nat.card (ZMod (Fintype.card F-1))=Nat.card Fˣ
    rw [Nat.card_zmod,Nat.card_units,Nat.card_eq_fintype_card])

def exponentAt (F : Type*) [Field F] [Fintype F] (i : ZMod (Fintype.card F-1)) : F :=
  ↑(chooseLog F (Multiplicative.ofAdd i))

theorem exponent_inj (F : Type*) [Field F] [Fintype F] : Function.Injective (exponentAt F) := by
  intro i j e
  exact Multiplicative.ofAdd.injective ((chooseLog F).injective (Units.ext e))

theorem exponent_ne (i : ZMod (Fintype.card F-1)) : exponentAt F i ≠ 0 :=
  (chooseLog F (Multiplicative.ofAdd i)).ne_zero

theorem exponent_exists (h : z ≠ 0) : ∃ i,exponentAt F i=z := by
  obtain ⟨v,hv⟩ := (chooseLog F).surjective (Units.mk0 z h)
  exact ⟨v.toAdd,congrArg Units.val hv⟩

theorem exponent_add (i j : ZMod (Fintype.card F-1)) :
    exponentAt F (i+j)=exponentAt F i*exponentAt F j := by
  have e : Multiplicative.ofAdd (i+j) = Multiplicative.ofAdd i * Multiplicative.ofAdd j := rfl
  rw [exponentAt,e,map_mul]
  rfl

theorem exponent_even (i : ZMod (Fintype.card F-1)) :
    (∃ z : F,z*z=exponentAt F i) ↔ Even i := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨v,rfl⟩ := exponent_exists (show z ≠ 0 by
      intro u
      apply exponent_ne (F:=F) i
      rw [← e,u,zero_mul])
    exact ⟨v,exponent_inj F (by rw [exponent_add,e])⟩
  rintro ⟨v,rfl⟩
  exact ⟨_,(exponent_add v v).symm⟩

end Larger.Inverse

end OddSecants
