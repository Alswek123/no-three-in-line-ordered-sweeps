import CyclicTangents
-- Affine oval argument adapted from our EqConic module.
noncomputable section
open Polynomial Finset Module
namespace CyclicTriples
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

variable {F I : Type*} [Field F]

/-- Standard nonsingular conic in homogeneous coordinates. -/
def parabEq (v : Vec F) := v.1^2 = v.2.1*v.2.2

namespace Oval
def mix (a b c : Vec F) : Vec F →ₗ[F] Vec F where
  toFun x := x.1 • a + x.2.1 • b + x.2.2 • c
  map_add' x y := by simp [add_smul]; abel
  map_smul' k x := by simp [smul_add,smul_smul]

def standard (a b c : F) : Vec F →ₗ[F] Vec F where
  toFun x := (b*c*x.2.2, a*x.1+c*x.2.2, b*c*(a*x.2.1+b*x.2.2))
  map_add' x y := by simp [Prod.ext_iff]; refine ⟨?_,?_,?_⟩ <;> ring
  map_smul' k x := by simp [Prod.ext_iff]; refine ⟨?_,?_,?_⟩ <;> ring

theorem standard_inj {a b c : F} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) :
    Function.Injective (standard a b c) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ e
  change (b*c*z,a*x+c*z,b*c*(a*y+b*z)) = (b*c*w,a*u+c*w,b*c*(a*v+b*w)) at e
  simp only [Prod.mk.injEq,mul_right_inj' (mul_ne_zero nb nc)] at e
  obtain ⟨rfl,h,k⟩ := e
  rw [add_left_inj,mul_right_inj' na] at h k
  rw [h,k]

theorem standard_eq {a b c : F} {p : Vec F}
    (e : a*p.1*p.2.1+b*p.1*p.2.2+c*p.2.1*p.2.2=0) :
    parabEq (standard a b c p) := by
  change (b*c*p.2.2)^2 = (a*p.1+c*p.2.2)*(b*c*(a*p.2.1+b*p.2.2))
  linear_combination -a*b*c*e

def liftPt (p : F × F) : Vec F := (p.1,p.2,1)
def row (p : F × F) (t : Option F) (b : F) : Vec F →ₗ[F] F where
  toFun x := (match t with
    | none => x.1-p.1*x.2.2
    | some m => (x.1-p.1*x.2.2)*m - (x.2.1-p.2*x.2.2)) / b
  map_add' x y := by cases t <;> simp <;> ring
  map_smul' k x := by cases t <;> simp <;> ring

namespace Arc
variable [Fintype F] [Fintype I] {v : I → F × F} (a : Arc v)
def g (i : I) := row (v i) (a.tangent i) (normProd v i)

theorem g_eval (i j : I) : a.g i (liftPt (v j)) = a.val i j := by
  cases h : a.tangent i <;> simp [g,row,liftPt,val,detDir,h]

theorem diagonal (i : I) : a.g i (liftPt (v i)) = 0 := by
  rw [a.g_eval,val]
  cases a.tangent i <;> simp [detDir]

theorem sym (odd : Odd (Fintype.card F)) (i j : I) :
    a.g i (liftPt (v j)) = a.g j (liftPt (v i)) := by
  by_cases n : i=j
  · rw [n]
  rw [a.g_eval,a.g_eval]
  exact (a.symmetric odd n).1

include a
/-- Segre's conclusion in the chart of an affine oval. -/
theorem conic (odd : Odd (Fintype.card F)) :
    ∃ T : Vec F →ₗ[F] Vec F, Function.Injective T ∧ ∀ i, parabEq (T (liftPt (v i))) := by
  have ht := odd_char odd
  have hi : 2 < (univ : Finset I).card := by rw [card_univ,a.size];have := odd_order odd;omega
  obtain ⟨i,_,j,_,k,_,ij,ik,jk⟩ := two_lt_card.mp hi
  let x := liftPt (v i)
  let y := liftPt (v j)
  let z := liftPt (v k)
  let A := a.g i y
  let B := a.g i z
  let C := a.g j z
  have na : A ≠ 0 := by unfold A y;rw [a.g_eval];exact (a.symmetric odd ij).2
  have nb : B ≠ 0 := by unfold B z;rw [a.g_eval];exact (a.symmetric odd ik).2
  have nc : C ≠ 0 := by unfold C z;rw [a.g_eval];exact (a.symmetric odd jk).2
  let M := mix x y z
  have m (u : Vec F) : M u = u.1 • x + u.2.1 • y + u.2.2 • z := rfl
  have ev (u : Vec F) : a.g i (M u) = u.2.1*A + u.2.2*B ∧
      a.g j (M u) = u.1*A + u.2.2*C ∧ a.g k (M u) = u.1*B + u.2.1*C := by
    rw [m]
    simp only [map_add,map_smul,smul_eq_mul,x,y,z,a.diagonal,mul_zero,zero_add,add_zero]
    rw [a.sym odd j i,a.sym odd k i,a.sym odd k j]
    exact ⟨rfl,rfl,rfl⟩
  have inj : Function.Injective M := by
    intro u w e
    have h : M (u-w) = 0 := by rw [map_sub,e,sub_self]
    obtain ⟨h1,h2,h3⟩ := ev (u-w)
    rw [h,map_zero] at h1 h2 h3
    have h4 : (u-w).2.2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht nb) nc)
      linear_combination -C*h1 - B*h2 + A*h3
    rw [h4,zero_mul,add_zero] at h1 h2
    have h5 := (mul_eq_zero.mp h1.symm).resolve_right na
    have h6 := (mul_eq_zero.mp h2.symm).resolve_right na
    exact sub_eq_zero.mp (Prod.ext h6 (Prod.ext h5 h4))
  let E := LinearEquiv.ofBijective M ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨(standard A B C).comp E.symm.toLinearMap,(standard_inj na nb nc).comp E.symm.injective,?_⟩
  intro r
  let u := E.symm (liftPt (v r))
  have hu : M u = liftPt (v r) := E.apply_symm_apply _
  obtain ⟨h1,h2,h3⟩ := ev u
  rw [hu, a.sym odd i r] at h1
  rw [hu, a.sym odd j r] at h2
  rw [hu, a.sym odd k r] at h3
  have h0 := a.diagonal r
  rw [← hu,m,map_add,map_add,map_smul,map_smul,map_smul] at h0
  change u.1 * a.g r x + u.2.1 * a.g r y + u.2.2 * a.g r z = 0 at h0
  rw [show a.g r x = _ from h1,show a.g r y = _ from h2,show a.g r z = _ from h3] at h0
  apply standard_eq (p:=u)
  apply mul_left_cancel₀ ht
  linear_combination h0
end Arc
end Oval
end CyclicTriples
