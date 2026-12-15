import LargeSubst

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

def Simple (x : K) (p : K[X]) := ∃ v, p = (X-C x)*v ∧ v.eval x ≠ 0

variable {x : K} {f g u y : K[X]} {w : K × K} {p B : Bi K}

theorem Simple.eval (h : Simple x f) : f.eval x = 0 := by
  obtain ⟨v,rfl,_⟩ := h
  simp

theorem Simple.mul (h : Simple x f) (hu : u.eval x ≠ 0) : Simple x (u*f) := by
  obtain ⟨v,rfl,hv⟩ := h
  exact ⟨u*v,by ring,by rw [eval_mul];exact mul_ne_zero hu hv⟩

theorem Simple.add2 (h : Simple x f) (hg : (X-C x)^2 ∣ g) : Simple x (f+g) := by
  obtain ⟨v,rfl,hv⟩ := h
  obtain ⟨a,rfl⟩ := hg
  exact ⟨v+(X-C x)*a,by ring,by simpa using hv⟩

theorem simple_der (h2 : (2:K) ≠ 0) (h : (X-C x)^2 ∣ f) (e : ¬(X-C x)^3 ∣ f) :
    Simple x (derivative f) := by
  obtain ⟨v,rfl⟩ := h
  have hv : v.eval x ≠ 0 := by
    intro a
    apply e
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ]
    exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr a)
  refine ⟨C 2*v+(X-C x)*derivative v,?_,?_⟩
  · rw [derivative_mul,derivative_X_sub_C_sq];ring
  simpa using mul_ne_zero h2 hv

theorem simple_slope (h2 : (2:K) ≠ 0) (ht : Touch p w x)
    (hy : (X-C x)^2 ∣ y-lineAt w)
    (hu : u.eval x ≠ 0) (hi : (X-C x)^2 ∣ u*(partY p).eval y-1) :
    Simple x (u*(slopeNum p).eval y-C w.1) := by
  have sd := (simple_der h2 ht.two ht.exact_two).mul (u:=-u)
    (by rw [eval_neg];exact neg_ne_zero.mpr hu)
  have t := dvd_add
    (dvd_sub (dvd_mul_of_dvd_right (hy.trans (diff_dvd (slopeNum p) _ _)) u)
      (dvd_mul_of_dvd_right (hy.trans (diff_dvd (partY p) _ _)) (u*C w.1)))
    (dvd_mul_of_dvd_left hi (C w.1))
  convert sd.add2 t using 1
  simp only [chain,lineAt_deriv,slopeNum,eval_neg]
  ring

theorem cut_congr (hy : (X-C x)^2 ∣ y-lineAt w)
    (hi : (X-C x)^2 ∣ u*(partY p).eval y-1)
    (hp : (X-C x)^2 ∣ p.eval y)
    (hs : Simple x (u*(slopeNum p).eval y-C w.1)) :
    (X-C x)^2 ∣ u*(cutNum p).eval y -
      ((fan w).line (-x)).comp (u*(slopeNum p).eval y) := by
  have t : (X-C x)^2 ∣ (X-C x)*(u*(slopeNum p).eval y-C w.1) := by
    rw [sq]
    exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr hs.eval)
  have h := dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hy (u*(partY p).eval y))
    (dvd_mul_of_dvd_left hi (lineAt w))) t)
    (dvd_mul_of_dvd_right hp (u*C (td p:K)))
  convert h using 1
  simp [cutNum,slopeNum,cc,xx,yy,fan,lineAt,mul_comp,add_comp]
  ring

end Larger

end OddSecants
