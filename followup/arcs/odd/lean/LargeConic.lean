import LargeTight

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

def conic (F : Type*) [Field F] [Fintype F] : Finset (PG F) :=
  insert (.inr none) (univ.image parab)

def tangent (t : F) : PG F := affine (some (2*t),-t^2)

@[simp] theorem conic_size : (conic F).card = Fintype.card F+1 := by
  rw [conic,card_insert_of_not_mem (by simp [parab]),card_image_of_injective _ parab_inj,card_univ]

theorem conic_mult (l : PG F) :
    multiplicity (conic F) l = (if Inc l (.inr none) then 1 else 0) +
      (univ.filter (fun x => Inc l (parab x))).card := by
  rw [multiplicity,card_filter,conic,sum_insert (by simp [parab]),
    sum_image parab_inj.injOn,card_filter]

omit [Fintype F] in
theorem tangent_inj (ht : (2:F) ≠ 0) : Function.Injective (tangent (F:=F)) := by
  intro t s he
  exact mul_left_cancel₀ ht (Option.some.inj (congrArg Prod.fst (affine_inj he)))

omit [Fintype F] in
theorem tangent_ne (t : F) : tangent t ≠ infinity F := by
  intro h
  obtain ⟨v,hv⟩ := aff_point (some (2*t),-t^2)
  exact infinity_inl v (h ▸ (show Inc (tangent t) (.inl v) from hv))

theorem odd_conic (ht : (2:F) ≠ 0) :
    oddSecants (conic F) = insert (infinity F) (univ.image tangent) := by
  ext l
  rw [oddSecants,mem_filter,and_iff_right (mem_univ _),mem_insert]
  rcases line_cases l with rfl|⟨⟨_|m,b⟩,rfl⟩
  · simp [conic_mult,parab]
  · have h : (univ.filter (fun x : F => x = b)) = {b} := by ext; simp
    have e : affine (none,b) ≠ infinity F := by
      intro t
      obtain ⟨x,hx⟩ := aff_point (none,b)
      rw [t] at hx
      exact infinity_inl _ hx
    simp [conic_mult,parab,h,intercept,e,tangent,affine_inj.eq_iff]
  have he : affine (some m,b) ≠ infinity F := by
    intro t
    obtain ⟨x,hx⟩ := aff_point (some m,b)
    rw [t] at hx
    exact infinity_inl _ hx
  have e : multiplicity (conic F) (affine (some m,b)) = (rootsAt m b).card := by
    simp [conic_mult,parab,intercept,rootsAt]
  rw [e,roots_parity ht,or_iff_right he]
  simp only [mem_image,mem_univ,true_and,tangent,affine_inj.eq_iff,Prod.mk.injEq,Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨m/2,mul_div_cancel₀ _ ht,rfl⟩
  rintro ⟨t,rfl,rfl⟩
  simp [tangentAt,ht]

theorem odd_conic_card (ht : (2:F) ≠ 0) : (oddSecants (conic F)).card = Fintype.card F+1 := by
  rw [odd_conic ht,card_insert_of_not_mem (by simpa using tangent_ne (F:=F)),
    card_image_of_injective _ (tangent_inj ht),card_univ]

end Larger

end OddSecants
