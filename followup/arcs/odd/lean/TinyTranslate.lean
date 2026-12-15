import TinyDichotomy

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

omit [Fintype F] in
/-- Three translates of a three-element set cannot all lie in the
same four-element set in order seven. -/
theorem moments_shift {A D : Finset F} (a : A.card=3) (d : D.card=4)
    {x : F} (hx : ∀ u ∈ A, u+x ∈ D) :
    (∑ u ∈ D, u^2) = (∑ u ∈ A, u^2) + 2*x*(∑ u ∈ A, u) + 3*x^2 +
      ((∑ u ∈ D, u) - (∑ u ∈ A, u) - 3*x)^2 := by
  let B := A.image (fun u => u+x)
  have inj : Function.Injective (fun u : F => u+x) := fun _ _ => add_right_cancel
  have sub : B ⊆ D := image_subset_iff.mpr hx
  have s : (D \ B).card = 1 := by
    rw [card_sdiff sub,d,show B = A.image (fun u => u+x) from rfl,card_image_of_injective _ inj,a]
  obtain ⟨z,hz⟩ := card_eq_one.mp s
  have h := sum_sdiff (f:=fun y => y) sub
  have k := sum_sdiff (f:=fun y => y^2) sub
  rw [hz,sum_singleton] at h k
  unfold B at h k
  rw [sum_image inj.injOn,sum_add_distrib,sum_const,a,nsmul_eq_mul] at h
  rw [sum_image inj.injOn] at k
  have eq : z = (∑ u ∈ D,u) - (∑ u ∈ A,u) - 3*x := by push_cast at h; linear_combination h
  have sq (u : F) : (u+x)^2 = u^2+2*x*u+x^2 := by ring
  simp_rw [sq] at k
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,a,nsmul_eq_mul] at k
  push_cast at k
  rw [eq] at k
  linear_combination -k

omit [Fintype F] in
theorem second_diff {x y a b d u : F} (xy : x ≠ y)
    (hx : u = a + 2*x*b + 3*x^2 + (d - b - 3*x)^2)
    (hy : u = a + 2*y*b + 3*y^2 + (d - b - 3*y)^2) :
    8*b - 6*d + 12*(x+y) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
  linear_combination hy-hx

theorem three_shifts (hq : Fintype.card F=7) (A B D : Finset F)
    (a : A.card=3) (b : B.card=3) (d : D.card=4)
    (e : ∀ x ∈ B, ∀ u ∈ A, u+x ∈ D) : False := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp b
  have t := moments_shift a d (e x (by simp))
  have r := second_diff xy t (moments_shift a d (e y (by simp)))
  have s := second_diff xz t (moments_shift a d (e z (by simp)))
  have n : (12:F) ≠ 0 := by
    intro h
    have p := cast_zero F
    rw [hq] at p
    norm_num at p
    exact (one_ne_zero : (1:F) ≠ 0) (by linear_combination 3*h - 5*p)
  exact mul_ne_zero n (sub_ne_zero.mpr yz) (by linear_combination r-s)

end Small

end OddSecants
