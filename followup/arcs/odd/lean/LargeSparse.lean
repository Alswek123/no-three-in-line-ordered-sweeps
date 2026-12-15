import LargeConic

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

omit [Fintype F] in
theorem tangent_inc {t x y : F} :
    Inc (Sum.inl (x,y)) (tangent t) ↔ (t-x)^2 = x^2-y := by
  rw [inc_swap,tangent,affine_inc]
  simp only [intercept]
  constructor <;> intro e <;> linear_combination e

theorem conic_sparse (ht : (2:F) ≠ 0) : Sparse (conic F) := by
  intro p
  rw [odd_conic ht]
  rcases p with ⟨x,y⟩|d
  · by_cases h : ∃ t, (t-x)^2 = x^2-y
    · obtain ⟨t,e⟩ := h
      have hs : (insert (infinity F) (univ.image tangent) ∩ linePoints (.inl (x,y))) ⊆
          {tangent t,tangent (2*x-t)} := by
        intro l hl
        rw [mem_inter,mem_insert,mem_line] at hl
        rcases hl with ⟨rfl|h,k⟩
        · exact (infinity_inl _ (inc_swap.mp k)).elim
        obtain ⟨u,_,rfl⟩ := mem_image.mp h
        have g := (tangent_inc.mp k).trans e.symm
        rw [mem_insert,mem_singleton]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with h|h
        · exact Or.inl (congrArg tangent (sub_left_inj.mp h))
        exact Or.inr (congrArg tangent (by linear_combination h))
      exact (card_le_card hs).trans (card_le_two)
    have e : (insert (infinity F) (univ.image tangent) ∩ linePoints (.inl (x,y))) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro l hl
      rw [mem_inter,mem_insert,mem_line] at hl
      rcases hl with ⟨rfl|h',k⟩
      · exact (infinity_inl _ (inc_swap.mp k)).elim
      obtain ⟨u,_,rfl⟩ := mem_image.mp h'
      exact h ⟨u,tangent_inc.mp k⟩
    simp [e]
  let a := d.getD 0 / 2
  have hs : (insert (infinity F) (univ.image tangent) ∩ linePoints (.inr d)) ⊆
      {infinity F,tangent a} := by
    intro l hl
    rw [mem_inter,mem_insert,mem_line] at hl
    rcases hl with ⟨rfl|h,k⟩
    · exact mem_insert_self ..
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    rw [inc_swap,tangent,affine_inf] at k
    subst d
    simp [a,ht]
  exact (card_le_card hs).trans card_le_two

end Larger

end OddSecants
