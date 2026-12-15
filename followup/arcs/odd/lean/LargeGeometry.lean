import LargeAffine
import OddDual

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}

theorem image_iff {α β : Type*} [DecidableEq β] {f : α → β} (S : Finset α)
    (h : Function.Injective f) {x : α} : f x ∈ S.image f ↔ x ∈ S := by
  simp [h.eq_iff]

theorem transform_line (p l : PG F) :
    (linePoints ((pull p).act l)).image (forward p).act = linePoints l := by
  ext x
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective (forward p).act_inj x
  rw [image_iff _ (forward p).act_inj,mem_line,mem_line,inc_change]

theorem pull_at (p : PG F) : (pull p).act (infinity F) = p := by
  apply equation_unique (F:=F)
  ext x
  rw [mem_line,mem_line,inc_change,← at_infinity]

@[simp] theorem line_card (p : PG F) : (linePoints p).card = Fintype.card F+1 := by
  have e : linePoints (infinity F) = univ.image (Sum.inr : Option F → PG F) := by
    ext x
    rcases x with x|x <;> simp [mem_line]
  have h := transform_line p (infinity F)
  rw [pull_at,e] at h
  have eq := congrArg Finset.card h
  rw [card_image_of_injective _ (forward p).act_inj,card_image_of_injective _ Sum.inr_injective,
    card_univ,Fintype.card_option] at eq
  exact eq

theorem line_cases (p : PG F) : p = infinity F ∨ ∃ l, affine l = p := by
  have h := mem_univ p
  rw [← all_lines,mem_insert,mem_image] at h
  simpa using h

theorem lines_inter (h : p ≠ l) : (linePoints p ∩ linePoints l).card = 1 := by
  obtain ⟨q,rfl⟩ := Finite.surjective_of_injective (pull p).act_inj l
  rcases line_cases q with rfl|⟨a,rfl⟩
  · exact (h (pull_at p).symm).elim
  have e : (linePoints p ∩ linePoints ((pull p).act (affine a))).image (forward p).act =
      {Sum.inr a.1} := by
    ext x
    obtain ⟨y,rfl⟩ := Finite.surjective_of_injective (forward p).act_inj x
    rw [image_iff _ (forward p).act_inj,mem_inter,mem_line,mem_line,
      inc_change,at_infinity,mem_singleton]
    cases (forward p).act y with
    | inl v => simp
    | inr t => simp [eq_comm]
  rw [← card_image_of_injective _ (forward p).act_inj,e,card_singleton]

theorem delta_size {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card + B.card := by
  have eq : A ∆ B = (A ∪ B) \ (A ∩ B) := by
    ext x
    simp only [mem_sdiff,mem_union,mem_inter,mem_symmDiff]
    tauto
  have sub : A ∩ B ⊆ A ∪ B := (inter_subset_left ..).trans (subset_union_left)
  rw [eq,two_mul,← Nat.add_assoc,card_sdiff_add_card_eq_card sub,card_union_add_card_inter]

end Larger

end OddSecants
