import LargeDual

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p : Bi K} {a b : K[X]} {x : K}

theorem diff_path (p : Bi K) (b : K[X]) :
    ∃ v : Bi K, v.eval b = (partY p).eval b ∧
      ∀ c, p.eval c - p.eval b = (c-b)*v.eval c := by
  obtain ⟨v,hv⟩ := X_sub_C_dvd_sub_C_eval (a:=b) (p:=p)
  refine ⟨v,?_,fun c => by simpa using congrArg (eval c) hv⟩
  have h := congrArg (fun g => (derivative g).eval b) hv
  simpa [derivative_mul,partY] using h.symm

theorem diff_dvd (p : Bi K) (a b : K[X]) : a-b ∣ p.eval a - p.eval b := by
  obtain ⟨v,_,hv⟩ := diff_path p b
  exact ⟨v.eval a,hv a⟩

theorem same_of_dvd {n : ℕ} (h : (X-C x)^(n+1) ∣ a-b) : a.eval x = b.eval x := by
  have h' := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) h
  rwa [dvd_iff_isRoot,IsRoot.def,eval_sub,sub_eq_zero] at h'

/-- A finite-order implicit lift starting at a double contact. -/
theorem lift_path (h : (X-C x)^2 ∣ p.eval b)
    (d : ((partY p).eval b).eval x ≠ 0) (n : ℕ) :
    ∃ c : K[X], (X-C x)^2 ∣ c-b ∧ (X-C x)^(n+2) ∣ p.eval c := by
  induction n with
  | zero => exact ⟨b,by simp,h⟩
  | succ n ih =>
    obtain ⟨a,ha,u,hu⟩ := ih
    have da : ((partY p).eval a).eval x ≠ 0 := by
      rw [Pencil.eval_same (same_of_dvd ha)];exact d
    obtain ⟨v,he,hv⟩ := diff_path p a
    let c := a + (X-C x)^(n+2) * C (-(u.eval x)/((partY p).eval a).eval x)
    have ec : c-a = (X-C x)^(n+2) * C (-(u.eval x)/((partY p).eval a).eval x) :=
      add_sub_cancel_left _ _
    have hd : (X-C x)^2 ∣ c-a := by rw [ec]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have hx := same_of_dvd hd
    refine ⟨c,by simpa only [sub_add_sub_cancel] using dvd_add hd ha,?_⟩
    have e := hv c
    rw [ec,hu,mul_assoc] at e
    rw [sub_eq_iff_eq_add.mp e,← mul_add,show n+1+2 = n+2+1 by omega,pow_succ]
    apply mul_dvd_mul (dvd_refl _)
    rw [dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,eval_C,
      Pencil.eval_same hx v,he,div_mul_cancel₀ _ da,neg_add_cancel]

theorem partX_C (v : K[X]) : partX (C v) = C (derivative v) := by
  ext i j
  rw [pX_coeff]
  cases i with
  | zero => rw [coeff_C_zero,coeff_C_zero,coeff_derivative,← Nat.cast_succ]
  | succ i => simp [coeff_C]

theorem chain (p : Bi K) (b : K[X]) :
    derivative (p.eval b) = (partX p).eval b + derivative b*(partY p).eval b := by
  induction p using Polynomial.induction_on with
  | C a => simp [partX_C,partY]
  | add p q hp hq =>
    simp only [eval_add,map_add,partX_add,partY,hp,hq]
    ring
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,eval_mul,eval_X,derivative_mul,h,partX_mul _ X,
      show partX (X : Bi K) = 0 from partX_y]
    simp only [partY,derivative_mul,derivative_X,eval_add,eval_mul,eval_X,eval_one,eval_zero]
    ring

end Larger

end OddSecants
