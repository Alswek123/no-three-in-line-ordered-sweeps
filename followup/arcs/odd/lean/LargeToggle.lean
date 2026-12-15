import LargeGeometry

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

variable {U V A B : Finset (PG F)}

@[simp] theorem delta_empty {α : Type*} [DecidableEq α] (s : Finset α) :
    s ∆ ∅ = s := by ext; simp [mem_symmDiff]

theorem delta_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∉ s) :
    insert a s = s ∆ {a} := by
  ext x
  simp only [mem_insert,mem_symmDiff,mem_singleton]
  by_cases e : x=a
  · simp [e,h]
  · simp [e]

theorem odd_add (hp : p ∉ A) :
    oddSecants (insert p A) = oddSecants A ∆ linePoints p := by
  have n : linePoints p ∉ A.image linePoints := by
    intro e
    obtain ⟨q,hq,hqp⟩ := mem_image.mp e
    exact hp (equation_unique hqp ▸ hq)
  rw [← duality,← duality,image_insert,sumLines,fold_insert n,id_eq,symmDiff_comm]
  rfl

theorem odd_toggle (A : Finset (PG F)) (p : PG F) :
    oddSecants (A ∆ {p}) = oddSecants A ∆ linePoints p := by
  by_cases hp : p ∈ A
  · have hn : p ∉ A.erase p := by simp
    have h : A = A.erase p ∆ {p} := (insert_erase hp).symm.trans (delta_insert hn)
    have e := odd_add hn
    rw [insert_erase hp] at e
    rw [show A ∆ {p} = A.erase p by
      conv_lhs => enter [1];rw [h]
      rw [symmDiff_symmDiff_cancel_right],e,symmDiff_symmDiff_cancel_right]
  rw [← delta_insert hp,odd_add hp]

theorem odd_extend (A : Finset (PG F)) (hp : p ∉ B) :
    oddSecants (A ∆ insert p B) = oddSecants (A ∆ B) ∆ linePoints p := by
  rw [delta_insert hp,← symmDiff_assoc,odd_toggle]

/-- The odd lines of the conic pass through each point at most twice. -/
def Sparse (A : Finset (PG F)) : Prop :=
  ∀ p : PG F, (oddSecants A ∩ linePoints p).card ≤ 2

omit [Field F] [Fintype F] in
theorem delta_inter (U V A : Finset (PG F)) :
    (U ∆ V) ∩ A = (U ∩ A) ∆ (V ∩ A) := by
  ext x
  simp only [mem_symmDiff,mem_inter]
  tauto

theorem toggled_meet (h : Sparse A) (hp : p ∉ B) :
    (oddSecants (A ∆ B) ∩ linePoints p).card ≤ B.card + 2 := by
  induction B using Finset.induction_on with
  | empty => simpa using h p
  | @insert q B hq ih =>
    rw [mem_insert,not_or] at hp
    rw [odd_extend _ hq,delta_inter,card_insert_of_not_mem hq]
    have d := delta_size (oddSecants (A ∆ B) ∩ linePoints p) (linePoints q ∩ linePoints p)
    rw [lines_inter (Ne.symm hp.1)] at d
    have := ih hp.2
    omega

theorem toggle_bound (h : Sparse A) (B : Finset (PG F)) :
    (oddSecants A).card + B.card * (Fintype.card F+1) ≤
    (oddSecants (A ∆ B)).card + B.card*(B.card+3) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have m := toggled_meet h hp
    have e := delta_size (oddSecants (A ∆ B)) (linePoints p)
    rw [line_card] at e
    rw [odd_extend _ hp,card_insert_of_not_mem hp]
    nlinarith

end Larger

end OddSecants
