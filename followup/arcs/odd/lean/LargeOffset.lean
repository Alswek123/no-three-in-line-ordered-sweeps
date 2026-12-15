import LargeSparse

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

def offset (x : F) : PG F := .inl (x,x^2-1)

omit [Fintype F] in
theorem offset_inj : Function.Injective (offset (F:=F)) :=
  fun _ _ e => congrArg Prod.fst (Sum.inl.inj e)

theorem offset_off (x : F) : offset x ∉ conic F := by
  simp [conic,parab,offset]
  intro t
  apply one_ne_zero (α:=F)
  linear_combination t

omit [Fintype F] in
theorem offset_inc {x t : F} : Inc (offset x) (tangent t) ↔ t = x+1 ∨ t = x-1 := by
  rw [offset,tangent_inc,sub_sub_cancel,sq_eq_one_iff]
  constructor
  · rintro (h|h)
    · left;linear_combination h
    right;linear_combination h
  rintro (rfl|rfl)
  · left;ring
  right;ring

theorem two_tangent (ht : (2:F) ≠ 0) (x : F) :
    (oddSecants (conic F) ∩ linePoints (offset x)).card = 2 := by
  apply le_antisymm (conic_sparse ht _)
  have ne : tangent (x+1) ≠ tangent (x-1) := (tangent_inj ht).ne (by
    intro h;apply ht;linear_combination h)
  have sub : {tangent (x+1),tangent (x-1)} ⊆ oddSecants (conic F) ∩ linePoints (offset x) := by
    intro l hl
    rw [mem_inter,odd_conic ht,mem_line]
    rcases mem_insert.mp hl with rfl|h
    · exact ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),offset_inc.mpr (Or.inl rfl)⟩
    rw [mem_singleton.mp h]
    exact ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),offset_inc.mpr (Or.inr rfl)⟩
  simpa only [card_pair ne] using card_le_card sub

theorem offset_arc {x y z : F} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (l : PG F) (hx : Inc (offset x) l) (hy : Inc (offset y) l) : ¬Inc (offset z) l := by
  intro hz
  rw [inc_swap,offset] at hx hy hz
  rcases line_cases l with rfl|⟨⟨_|m,b⟩,rfl⟩
  · exact infinity_inl _ hx
  · rw [affine_inc] at hx hy
    exact xy (hx.trans hy.symm)
  simp only [affine_inc,intercept] at hx hy hz
  have e : x+y=m := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
    linear_combination hx - hy
  have f : x+z=m := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xz)
    linear_combination hx - hz
  exact yz (add_left_cancel (e.trans f.symm))

end Larger

end OddSecants
