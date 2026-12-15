import TinyAvoid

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

def roots (F : Type*) [Field F] [Fintype F] : Finset F :=
  univ.filter (fun z => z^3 = 1)

@[simp] theorem mem_roots {u : F} : u ∈ roots F ↔ u^3=1 := by simp [roots]

theorem roots_le (F : Type*) [Field F] [Fintype F] : (roots F).card ≤ 3 := by
  let p : F[X] := X^3-1
  have e : p.natDegree = 3 := by
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have np : p ≠ 0 := by rintro h; rw [h,natDegree_zero] at e;contradiction
  have d : sepPoly (roots F) ∣ p := by
    apply sep_dvd
    intro t ht
    simp [p,mem_roots.mp ht]
  have := natDegree_le_of_dvd d np
  rwa [sep_deg,e] at this

theorem roots7 (hq : Fintype.card F=7) :
    roots F = {1,2,4} ∧ (roots F).card = 3 := by
  have s := cast_zero F
  rw [hq] at s
  norm_num at s
  have m : (2:F)^3 = 1 := by linear_combination s
  have k : (4:F)^3 = 1 := by linear_combination 9*s
  have a : (1:F) ≠ 2 := by intro h;exact (one_ne_zero : (1:F) ≠ 0) (by linear_combination -h)
  have b : (1:F) ≠ 4 := by intro h;exact seven_not_three hq (by linear_combination -h)
  have t : (2:F) ≠ 4 := by
    intro h
    exact (one_ne_zero : (1:F) ≠ 0) (by linear_combination s+3*h)
  have r : ({1,2,4}:Finset F).card = 3 := by simp [a,b,t]
  have e : ({1,2,4}:Finset F) = roots F := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,m,k]
    rw [r]
    exact roots_le F
  exact ⟨e.symm,e ▸ r⟩

theorem rooted (hq : Fintype.card F = 7) : Avoid (roots F) (roots F) (roots F) := by
  have n : (0:F) ∉ roots F := by simp
  have r := (roots7 hq).2
  refine ⟨r,r,r,n,n,n,?_⟩
  intro x hx y hy z hz e
  have w : x = -(y*z) := eq_neg_of_add_eq_zero_left e
  have h := mem_roots.mp hx
  rw [w,show (-(y*z))^3 = -((y*z)^3) by ring,mul_pow,mem_roots.mp hy,mem_roots.mp hz] at h
  have p : Odd (Fintype.card F) := by rw [hq];decide
  exact odd_char p (by linear_combination -h)

end Small

end OddSecants
