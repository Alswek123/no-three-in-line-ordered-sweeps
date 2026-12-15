import LargeDualEquation
import OddDirection

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {F : Type*} [Field F]

def quad (a b c d e x y : K) := x^2*a+(x*y)*b+y^2*c+x*d+y*e

theorem separate [Algebra F K] {t : K} (ht : t ≠ 0) :
    ∃ l : K →ₗ[F] F, l t ≠ 0 := by
  let f : F →ₗ[F] K := LinearMap.id.smulRight t
  have i : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y e
    change x • t = y • t at e
    rw [Algebra.smul_def,Algebra.smul_def] at e
    exact (algebraMap F K).injective (mul_right_cancel₀ ht e)
  obtain ⟨l,h⟩ := f.exists_leftInverse_of_injective i
  refine ⟨l,?_⟩
  have e := DFunLike.congr_fun h 1
  change l ((1:F) • t) = 1 at e
  rw [one_smul] at e
  exact e.trans_ne one_ne_zero

theorem descend (f : F →+* K) (a b c d e : K) (h : d ≠ 0 ∨ e ≠ 0) :
    ∃ a' b' c' d' e' : F, (d' ≠ 0 ∨ e' ≠ 0) ∧ ∀ x y : F,
    quad a b c d e (f x) (f y) = 0 → quad a' b' c' d' e' x y = 0 := by
  letI : Algebra F K := f.toAlgebra
  have t : ∃ l : K →ₗ[F] F, l d ≠ 0 ∨ l e ≠ 0 := by
    rcases h with h|h
    · obtain ⟨l,hl⟩ := separate (F:=F) h
      exact ⟨l,Or.inl hl⟩
    obtain ⟨l,hl⟩ := separate (F:=F) h
    exact ⟨l,Or.inr hl⟩
  obtain ⟨l,hl⟩ := t
  refine ⟨l a,l b,l c,l d,l e,hl,?_⟩
  intro x y he
  have hm (u : F) (v : K) : l (f u * v) = u * l v := map_smul l u v
  have t := congrArg l he
  simp only [quad,map_add,map_zero,← map_pow,← map_mul,hm] at t
  exact t

theorem relation_quad (ht : (2:K) ≠ 0) {A B C D : K} (ha : A ≠ 0) (hd : D ≠ 0) (u t : K) :
    ∃ a b c d e, (d ≠ 0 ∨ e ≠ 0) ∧ ∀ x y,
      relation A B C D (y-u*x) ((y-u*x)*t+x) = quad a b c d e x y := by
  let l := 1-u*t
  let n := B^2-4*A*C
  let f := -4*A*D
  have nf : f ≠ 0 := by
    have h4 : (4:K) ≠ 0 := by rw [show (4:K)=2*2 by ring]; exact mul_ne_zero ht ht
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4) ha) hd
  refine ⟨D^2*u^2 + 2*D*B*u*l + n*l^2,
    -(2*D^2*u) - 2*D*B*(l-u*t) + 2*n*l*t,
    D^2 - 2*D*B*t + n*t^2, f*l,f*t,?_,?_⟩
  · by_cases h : t = 0
    · exact Or.inl (by simpa [l,h] using nf)
    exact Or.inr (mul_ne_zero nf h)
  intro x y
  unfold relation quad n f l
  ring

end Larger

end OddSecants
