import AxisCyclic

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

/-- Distinct even residues in a cyclic sumset, allowing repeated summands. -/
def evenSums {m : ℕ} (D : Finset (ZMod m)) := (image₂ (· + ·) D D).filter Even

def fromPowers (F : Type*) [Field F] [Fintype F] (D : Finset (ZMod (Fintype.card F-1))) :=
  (D.image (exponentAt F)).image parab

theorem fromPowers_data (D : Finset (ZMod (Fintype.card F-1))) :
    fromPowers F D ⊆ conic F ∧ multiplicity (fromPowers F D) (zeroAxis F)=0 ∧
      (fromPowers F D).card=D.card := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ z))
  · rw [multiplicity,card_eq_zero]
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp,i⟩ := mem_filter.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact exponent_ne u ((axis_par _).mp i)
  rw [fromPowers,card_image_of_injective _ parab_inj,card_image_of_injective _ (exponent_inj F)]

theorem powers_cover (sa : A ⊆ conic F) (off : multiplicity A (zeroAxis F)=0) :
    ∃ D,fromPowers F D=A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,by simp [fromPowers]⟩
  | @insert p A hp ih =>
    have o : ¬Inc (zeroAxis F) p := by
      intro y
      have z : 0 < multiplicity (insert p A) (zeroAxis F) :=
        card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_insert_self ..,y⟩⟩
      omega
    obtain ⟨D,eq⟩ := ih ((subset_insert ..).trans sa)
      (Nat.eq_zero_of_le_zero ((mult_mono _ (subset_insert ..)).trans_eq off))
    have e := sa (mem_insert_self p A)
    rw [conic,mem_insert] at e
    rcases e with rfl|e
    · exact (o (axis_inf F)).elim
    obtain ⟨z,_,rfl⟩ := mem_image.mp e
    obtain ⟨i,rfl⟩ := exponent_exists (show z ≠ 0 by rwa [axis_par] at o)
    exact ⟨insert i D,by rw [fromPowers,image_insert,image_insert,← eq,fromPowers]⟩

theorem powers_sum (h : Odd (Fintype.card F)) (D : Finset (ZMod (Fintype.card F-1))) :
    (exterior F ∩ shadow (fromPowers F D) (zeroAxis F)).card=(evenSums D).card := by
  let f := poleAt ∘ exponentAt F
  have g : exterior F ∩ shadow (fromPowers F D) (zeroAxis F)=(evenSums D).image f := by
    rw [fromPowers,shadow_products (odd_char h)]
    ext p
    constructor
    · intro hp
      obtain ⟨he,hp⟩ := mem_inter.mp hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      rw [← exponent_add,pole_ext h (exponent_ne _),exponent_even] at he
      exact mem_image.mpr ⟨u+v,mem_filter.mpr ⟨mem_image₂.mpr ⟨u,hu,v,hv,rfl⟩,he⟩,
        congrArg poleAt (exponent_add u v)⟩
    intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,ev⟩ := mem_filter.mp hi
    refine mem_inter.mpr ⟨(pole_ext h (exponent_ne i)).mpr ((exponent_even i).mpr ev),?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_image₂.mp hi
    apply mem_image_of_mem poleAt
    exact mem_image₂.mpr ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,(exponent_add u v).symm⟩
  rw [g,card_image_of_injective _ (pole_inj.comp (exponent_inj F))]

end Larger.Inverse

end OddSecants
