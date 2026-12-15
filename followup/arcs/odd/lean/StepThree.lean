import StepLayers
import StepInternal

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

theorem one_more (h : Odd (Fintype.card F)) (hp : p ∉ conic F) :
    (oddSecants (insert p (conic F))).card +
      2*(oddSecants (conic F) ∩ linePoints p).card = 2*Fintype.card F+2 := by
  have e := delta_size (oddSecants (conic F)) (linePoints p)
  rw [line_card,odd_conic_card (odd_char h)] at e
  rw [odd_add hp]
  omega

theorem first_two (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card=Fintype.card F+2) (cl : Close 2 S) :
    (oddSecants S).card=2*Fintype.card F-2 ∨ (oddSecants S).card=2*Fintype.card F+2 := by
  obtain ⟨T,t⟩ := cl
  have u := delta_size (conic F) (S.image T.act)
  have a := card_le_card
    (show conic F ∩ S.image T.act ⊆ conic F from inter_subset_left)
  rw [conic_size,card_image_of_injective _ T.act_inj,sz] at u
  rw [conic_size] at a
  obtain ⟨p,ep⟩ := card_eq_one.mp (show (conic F ∆ S.image T.act).card=1 by omega)
  have d : conic F ∆ {p}=S.image T.act := by
    rw [← ep,symmDiff_symmDiff_cancel_left]
  have hp : p ∉ conic F := by
    intro bad
    have b := delta_size (conic F) {p}
    rw [d,card_image_of_injective _ T.act_inj,sz,inter_eq_right.mpr (singleton_subset_iff.mpr bad),
      card_singleton,conic_size] at b
    omega
  rw [← delta_insert hp] at d
  have o := one_more h hp
  rw [d,T.invariant] at o
  have e := parity (conic F) (linePoints p)
  rw [inter_comm,pinned,if_neg hp,conic_size] at e
  have i := conic_sparse (odd_char h) p
  rw [Nat.odd_iff] at h
  omega

/-- The first three distinct weights at size q+2, including all attainments. -/
theorem spectrum_three (h : Odd (Fintype.card F)) (hq : 1135 ≤ Fintype.card F)
    {w : ℕ} (hw : w ≤ 4*Fintype.card F-12) :
    (∃ S : Finset (PG F), S.card=Fintype.card F+2 ∧ (oddSecants S).card=w) ↔
      w=2*Fintype.card F-2 ∨ w=2*Fintype.card F+2 ∨ w=4*Fintype.card F-12 := by
  have q : Wide 3 (Fintype.card F) := by unfold Wide;omega
  have k : value 3 2 (Fintype.card F)=Fintype.card F+2 := by unfold value;omega
  have i : index 3 2 (Fintype.card F)=4*Fintype.card F-12 := by unfold index base;omega
  constructor
  · rintro ⟨S,sz,rfl⟩
    rcases hw.eq_or_lt with t|t
    · exact Or.inr (Or.inr t)
    have z := (band (by decide) q h (b:=2) (by decide) S (sz.trans k.symm)).mp (t.trans_eq i.symm)
    exact or_assoc.mp (Or.inl (first_two h S sz z))
  rintro (rfl|rfl|rfl)
  · refine ⟨insert (offset (0:F)) (conic F),?_,?_⟩
    · rw [card_insert_of_not_mem (offset_off _),conic_size]
    have a := one_more h (offset_off (0:F))
    rw [two_tangent (odd_char h)] at a
    omega
  · obtain ⟨p,off,c⟩ := inside_exists h
    refine ⟨insert p (conic F),?_,?_⟩
    · rw [card_insert_of_not_mem off,conic_size]
    have a := one_more h off
    rw [c] at a
    omega
  rw [← k,← i]
  exact attain (by decide) q h (by decide)

end Larger.Inverse

end OddSecants
