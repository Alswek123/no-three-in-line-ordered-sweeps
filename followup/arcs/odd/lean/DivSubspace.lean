import DivGroup

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse

variable {F : Type*} [Field F] [Fintype F]

theorem additive_centres {n : ℕ} (ht : (2:F) ≠ 0) (v : n ∣ Fintype.card F) :
    ∃ U : Finset F,U.card=n ∧ ∀ m ∈ U,centre U m := by
  rw [← Nat.card_eq_fintype_card] at v
  obtain ⟨H,c⟩ := divisor_order v
  letI : Fintype H := Fintype.ofFinite H
  let U := univ.image (Subtype.val : H → F)
  have e (x : F) : x ∈ U ↔ x ∈ H := by
    constructor
    · intro t
      obtain ⟨u,_,rfl⟩ := mem_image.mp t
      exact u.2
    exact fun h => mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩
  have i : Function.Injective (fun x : F => 2*x) := fun _ _ t => mul_left_cancel₀ ht t
  have w : U.image (fun x => 2*x)=U := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ i])
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [e,two_mul]
    exact H.add_mem ((e _).mp ha) ((e _).mp ha)
  refine ⟨U,?_,?_⟩
  · rw [show U=univ.image (Subtype.val : H → F) by rfl,
      card_image_of_injective _ Subtype.val_injective,card_univ,← Nat.card_eq_fintype_card,c]
  intro m hm
  refine ⟨?_,fun x hx => (e _).mpr (H.sub_mem ((e _).mp hm) ((e _).mp hx))⟩
  obtain ⟨a,ha,u⟩ := mem_image.mp (w.symm ▸ hm : m ∈ U.image (fun x => 2*x))
  change 2*a=m at u
  rw [← u,mul_div_cancel_left₀ _ ht]
  exact ha

end Larger.Inverse

end OddSecants
