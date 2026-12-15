import StepEdgeStandard
import StepThree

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
variable {D : Finset (PG F)}

omit [Fintype F] in
theorem mult_mono (l : PG F) (e : A ⊆ B) : multiplicity A l ≤ multiplicity B l :=
  card_le_card (filter_subset_filter _ e)

theorem off_axis (sub : B ⊆ linePoints l) (ne : l ≠ x) : multiplicity B x ≤ 1 := by
  rw [as_inter]
  exact (card_le_card (inter_subset_inter sub (Subset.refl _))).trans_eq (lines_inter ne)

theorem on_axis (sub : B ⊆ linePoints l) : multiplicity B l = B.card := by
  rw [as_inter,inter_eq_left.mpr sub]

theorem lines_at (sub : B ⊆ linePoints l) (ne : x ∉ linePoints l) :
    (linePoints x ∩ oddSecants B).card=B.card := by
  have e : x ∉ B := fun h => ne (sub h)
  rw [(flag_lower B (linePoints x)).2.mpr ?_,pinned,if_neg e,add_zero]
  intro y hy
  apply off_axis sub
  intro t
  subst y
  exact ne (mem_line.mpr (inc_swap.mp (mem_line.mp hy)))

theorem pencil_in (sub : B ⊆ linePoints l) (od : Odd B.card) (hp : p ∈ B) :
    linePoints p ⊆ oddSecants B := by
  intro y hy
  rw [oddSecants,mem_filter,and_iff_right (mem_univ _)]
  by_cases e : l=y
  · subst y
    rw [on_axis sub]
    exact od
  have a := off_axis sub e
  have b : 0 < multiplicity B y :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,inc_swap.mp (mem_line.mp hy)⟩⟩
  rw [Nat.odd_iff]
  omega

theorem axis_three (bc : B.card=3) (sub : B ⊆ linePoints l) :
    (oddSecants B).card=3*Fintype.card F+1 := by
  have e := (flag_lower B (univ.erase l)).2.mpr (fun _ hx => off_axis sub (mem_erase.mp hx).1.symm)
  have i := sum_erase_add (univ : Finset (PG F)) (multiplicity B) (mem_univ l)
  rw [first_moment,on_axis sub,bc] at i
  have t : l ∈ oddSecants B := by
    rw [oddSecants,mem_filter,and_iff_right (mem_univ _),on_axis sub,bc]
    decide
  have u : univ.erase l ∩ oddSecants B = (oddSecants B).erase l := by ext;simp
  rw [u,card_erase_of_mem t] at e
  have pos := card_pos.mpr (show (oddSecants B).Nonempty from ⟨l,t⟩)
  omega

theorem three_disjunction (B : Finset (PG F)) (bc : B.card=3) :
    Arc B ∨ ∃ l : PG F,B ⊆ linePoints l := by
  by_cases a : Arc B
  · exact Or.inl a
  unfold Arc at a
  push_neg at a
  obtain ⟨l,h⟩ := a
  rw [as_inter] at h
  have e := eq_of_subset_of_card_le (show B ∩ linePoints l ⊆ B from inter_subset_left)
    (by omega)
  exact Or.inr ⟨l,by conv_lhs => rw [← e]
                     exact inter_subset_right⟩

end Larger.Inverse

end OddSecants
