import OddProjectiveLower

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- For each slope m there is a unique intercept giving an odd
number of intersections with the affine parabola. -/
def tangentAt (m : F) : F := -(m/2)^2

def rootsAt (m b : F) := univ.filter fun x : F => x^2 - m*x = b

omit [Fintype F] in
theorem tangent_root (ht : (2:F) ≠ 0) {m x : F} :
    x^2 - m*x = tangentAt m ↔ x = m/2 := by
  have e : x^2-m*x-tangentAt m = (x-m/2)^2 := by
    unfold tangentAt
    field_simp
    ring
  rw [← sub_eq_zero,e,sq_eq_zero_iff,sub_eq_zero]

theorem roots_parity (ht : (2:F) ≠ 0) (m b : F) :
    Odd (rootsAt m b).card ↔ b = tangentAt m := by
  by_cases hb : b = tangentAt m
  · have e : rootsAt m b = {m/2} := by
      ext x
      simp [rootsAt,hb,tangent_root ht]
    rw [e]
    simp [hb]
  rw [iff_false_intro hb,iff_false]
  by_cases hn : (rootsAt m b).Nonempty
  · obtain ⟨x,hx⟩ := hn
    have h : x^2 - m*x = b := (mem_filter.mp hx).2
    have ne : x ≠ m-x := by
      intro he
      apply hb
      rw [← h,tangent_root ht,eq_div_iff ht]
      linear_combination he
    have e : rootsAt m b = {x,m-x} := by
      ext y
      simp only [rootsAt,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro hy
        have v : (y-x)*(y-(m-x)) = 0 := by linear_combination hy - h
        simpa only [sub_eq_zero] using mul_eq_zero.mp v
      rintro (rfl|rfl)
      · exact h
      linear_combination h
    rw [e,card_pair ne]
    decide
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  simp

def parab (x : F) : PG F := .inl (x,x^2)

omit [Fintype F] in
theorem parab_inj : Function.Injective (parab (F := F)) :=
  fun _ _ e => congrArg Prod.fst (Sum.inl.inj e)

/-- The conic and one external point. -/
def exampleSet (F : Type*) [Field F] [Fintype F] : Finset (PG F) :=
  insert (.inr none) (insert (.inr (some 0)) (univ.image parab))

theorem example_size : (exampleSet F).card = Fintype.card F + 2 := by
  rw [exampleSet,card_insert_of_not_mem (by simp [parab]),
    card_insert_of_not_mem (by simp [parab]),card_image_of_injective _ parab_inj,card_univ]

theorem example_mult (l : PG F) :
    multiplicity (exampleSet F) l = (if Inc l (.inr none) then 1 else 0) +
      ((if Inc l (.inr (some 0)) then 1 else 0) +
      (univ.filter (fun x => Inc l (parab x))).card) := by
  rw [multiplicity,card_filter,exampleSet,sum_insert (by simp [parab]),
    sum_insert (by simp [parab]),sum_image parab_inj.injOn,card_filter]

theorem infinity_even :
    ¬ Odd (multiplicity (exampleSet F) (infinity F)) := by
  simp [example_mult,parab]

theorem vertical_even (b : F) :
    ¬ Odd (multiplicity (exampleSet F) (affine (none,b))) := by
  have h : (univ.filter (fun x : F => x = b)) = {b} := by ext; simp
  simp [example_mult,parab,intercept,h]

theorem nonvertical (m b : F) :
    multiplicity (exampleSet F) (affine (some m,b)) =
      (rootsAt m b).card + (if m = 0 then 1 else 0) := by
  simp [example_mult,parab,intercept,rootsAt,add_comm]

theorem horizontal_odd (ht : (2:F) ≠ 0) (b : F) :
    Odd (multiplicity (exampleSet F) (affine (some 0,b))) ↔ b ≠ 0 := by
  rw [nonvertical,if_pos rfl,Nat.odd_add_one,roots_parity ht]
  simp [tangentAt]

theorem slope_odd (ht : (2:F) ≠ 0) (m b : F) (hm : m ≠ 0) :
    Odd (multiplicity (exampleSet F) (affine (some m,b))) ↔ b = tangentAt m := by
  rw [nonvertical,if_neg hm,add_zero,roots_parity ht]

end OddSecants
