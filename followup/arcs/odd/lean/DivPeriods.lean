import SplitStandard

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse

variable {F : Type*} [Field F] [Fintype F]

def periods (U : Finset F) : AddSubgroup F where
  carrier := {z : F | ∀ x : F,x ∈ U ↔ x+z ∈ U}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc]
    exact (ha x).trans (hb (x+a))
  neg_mem' := by
    intro a ha x
    have e := ha (x+ -a)
    rw [add_assoc,neg_add_cancel,add_zero] at e
    exact e.symm

omit [Fintype F] in
theorem reverse_mem {U : Finset F} {a : F} (m : centre U a) (x : F) :
    x ∈ U ↔ a-x ∈ U := by
  exact ⟨m.2 x,fun h => by simpa using m.2 _ h⟩

omit [Fintype F] in
theorem difference_period {U : Finset F} {a b : F} (m : centre U a) (n : centre U b) :
    a-b ∈ periods U := by
  intro x
  rw [show x+(a-b)=a-(b-x) by ring]
  exact (reverse_mem n _).trans (reverse_mem m _)

theorem divisor_from_centres {U V : Finset F} (pos : 0 < U.card)
    (same : U.card=V.card) (g : ∀ m ∈ V, centre U m) :
    U.card ∣ Fintype.card F := by
  let H := periods U
  letI : Fintype H := Fintype.ofFinite H
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < V.card by omega)
  let f : V → H := fun a => ⟨a.1-b,difference_period (g _ a.2) (g _ hb)⟩
  have i : Function.Injective f := by
    intro a c e
    have t := congrArg Subtype.val e
    exact Subtype.ext (sub_left_inj.mp t)
  let z : H → U := fun u => ⟨x+u.1,(u.2 x).mp hx⟩
  have j : Function.Injective z := by
    intro a c e
    have t := congrArg Subtype.val e
    exact Subtype.ext (add_left_cancel t)
  have p := Fintype.card_le_of_injective _ i
  have q := Fintype.card_le_of_injective _ j
  rw [Fintype.card_coe] at p q
  have d := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at d
  rwa [show U.card=Fintype.card H by omega]

end Larger.Inverse

end OddSecants
