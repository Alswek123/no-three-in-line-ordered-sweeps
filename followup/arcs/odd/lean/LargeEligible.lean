import LargeToggle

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
variable {A B R : Finset (PG F)}

structure Eligible (A R : Finset (PG F)) : Prop where
  two : ∀ p ∈ R, (oddSecants A ∩ linePoints p).card = 2
  separate : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → ∀ l, Inc p l → Inc q l → l ∉ oddSecants A
  arc : ∀ p ∈ R, ∀ q ∈ R, ∀ r ∈ R, p ≠ q → p ≠ r → q ≠ r →
    ∀ l, Inc p l → Inc q l → ¬Inc r l

def Tight (A R : Finset (PG F)) :=
  (oddSecants A).card + R.card * (Fintype.card F+1) =
    (oddSecants (A ∆ R)).card + R.card*(R.card+3)

theorem off_change (h : ∀ p ∈ B,¬Inc p l) :
    l ∈ oddSecants (A ∆ B) ↔ l ∈ oddSecants A := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    rw [odd_extend _ hp,mem_symmDiff,mem_line,ih (fun q hq => h q (mem_insert_of_mem hq))]
    simp [h p (mem_insert_self ..)]

theorem Eligible.maximal (h : Eligible A R) (hs : B ⊆ R) (hp : p ∈ R) (hn : p ∉ B) :
    (oddSecants (A ∆ B) ∩ linePoints p).card = B.card + 2 := by
  induction B using Finset.induction_on with
  | empty => simpa using h.two p hp
  | @insert q B hq ih =>
    obtain ⟨ne,nb⟩ := not_or.mp (mt mem_insert.mpr hn)
    have qr := hs (mem_insert_self ..)
    have sub : B ⊆ R := fun _ hr => hs (mem_insert_of_mem hr)
    have e : ((oddSecants (A ∆ B) ∩ linePoints p) ∩ (linePoints q ∩ linePoints p)) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro l hl
      simp only [mem_inter,mem_line] at hl
      have x : ∀ r ∈ B, ¬Inc r l := by
        intro r hr
        exact h.arc p hp q qr r (sub hr) ne (by rintro rfl;contradiction)
          (by rintro rfl;contradiction) l hl.1.2 hl.2.1
      exact h.separate p hp q qr ne l hl.1.2 hl.2.1 ((off_change x).mp hl.1.1)
    have d := delta_size (oddSecants (A ∆ B) ∩ linePoints p) (linePoints q ∩ linePoints p)
    rw [e,card_empty,lines_inter (Ne.symm ne),ih sub nb] at d
    rw [odd_extend _ hq,delta_inter,card_insert_of_not_mem hq]
    omega

theorem Eligible.tight_aux (h : Eligible A R) (hs : B ⊆ R) : Tight A B := by
  induction B using Finset.induction_on with
  | empty => simp [Tight]
  | @insert p B hp ih =>
    have sub : B ⊆ R := fun _ hr => hs (mem_insert_of_mem hr)
    have m := h.maximal sub (hs (mem_insert_self ..)) hp
    have e := delta_size (oddSecants (A ∆ B)) (linePoints p)
    rw [line_card] at e
    specialize ih sub
    unfold Tight at ih ⊢
    rw [odd_extend _ hp,card_insert_of_not_mem hp]
    nlinarith

theorem Eligible.tight (h : Eligible A R) : Tight A R := h.tight_aux (Subset.refl _)

end Larger

end OddSecants
