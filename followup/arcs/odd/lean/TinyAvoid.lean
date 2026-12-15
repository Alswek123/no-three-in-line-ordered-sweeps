import TinyAxes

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

structure Avoid (A B D : Finset F) : Prop where
  a : A.card = 3
  b : B.card = 3
  d : D.card = 3
  na : (0:F) ∉ A
  nb : (0:F) ∉ B
  nd : (0:F) ∉ D
  miss : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ D, x + y*z ≠ 0

def triangleSet (A B D : Finset F) : Finset (PG F) :=
  A.image (atX 0) ∪ B.image (atY 0) ∪ D.image far

theorem Sides.axes (h : Sides S a c d) :
    ∃ (T : Projectivity F) (A B D : Finset F),
      Avoid A B D ∧ S.image T.act = triangleSet A B D := by
  let T := frame h.nonconcurrent
  obtain ⟨u,v,w⟩ := frame_eq h.nonconcurrent
  obtain ⟨A,ha,eA⟩ := param_vert T h.ca 0 u (off_side T h.ac0 w (by simp [V]))
  obtain ⟨B,hb,eB⟩ := param_hor T h.cc v (off_side T h.bc0 w (by simp [H]))
  obtain ⟨D,hd,eD⟩ := param_inf T h.cd' w (off_side T h.ac0.symm u (by simp [upright,V]))
  refine ⟨T,A,B,D,⟨ha,hb,hd,?_,?_,?_,?_⟩,?_⟩
  · intro hx
    exact off_side T h.ab0 v (p:=atX 0 0) (by simp [atX,line,intercept])
      (by rw [eA];exact mem_image_of_mem _ hx)
  · intro hx
    exact off_side T h.ab0.symm u (p:=atY 0 0) (by simp [atY,upright,intercept])
      (by rw [eB];exact mem_image_of_mem _ hx)
  · intro hx
    exact off_side T h.bc0.symm v (p:=far 0) (by simp [far,line])
      (by rw [eD];exact mem_image_of_mem _ hx)
  · intro x hx y hy z hz e
    apply h.no_image T (p:=atX 0 x) (x:=atY 0 y) (y:=far z) (l:=line z x)
      (by rw [eA];exact mem_image_of_mem _ hx)
      (by rw [eB];exact mem_image_of_mem _ hy)
      (by rw [eD];exact mem_image_of_mem _ hz)
    · simp [line,atX,intercept]
    · simp [line,atY,intercept];linear_combination -e
    simp [line,far]
  conv_lhs => rw [h.cover]
  rw [image_union,image_union,eA,eB,eD]
  rfl

end Small

end OddSecants
