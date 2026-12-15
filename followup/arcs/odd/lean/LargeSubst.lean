import LargeContact

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

def param (a b : K[X]) := applyAt C a b

@[simp] theorem paramx (a b : K[X]) : param a b (xx K) = a := at_x ..
@[simp] theorem paramy (a b : K[X]) : param a b (yy K) = b := at_y ..
@[simp] theorem paramc (a b : K[X]) (v : K) : param a b (cc v) = C v := at_cc ..

theorem param_comp (a b : K[X]) (p : Bi K) :
    param a (b.comp a) p = (p.eval b).comp a := by
  have e : param a (b.comp a) = (compRingHom a).comp (evalRingHom b) := by
    refine hom_ext (fun c => ?_) ?_ ?_ <;> simp [param,applyAt,cc,xx,yy]
  exact DFunLike.congr_fun e p

theorem num_dvd {a b c Q : Bi K} {n : ℕ} (h : td Q ≤ n) {y t u : K[X]}
    (hi : t ∣ u*c.eval y - 1) (he : t ∣ (numerator a b c n Q).eval y) :
    t ∣ param (u*a.eval y) (u*b.eval y) Q := by
  let I := Ideal.span ({t} : Set K[X])
  let l := Ideal.Quotient.mk I
  let w := l.comp (evalRingHom y)
  have inv : l u * w c = 1 := by
    have h' : l (u*c.eval y) = l 1 :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hi)
    rw [map_mul,map_one] at h'
    exact h'
  have ev (v : Bi K) : w v = l (u*v.eval y) * w c := by
    rw [map_mul,mul_comm (l u),mul_assoc,inv,mul_one]
    rfl
  have z : w (numerator a b c n Q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr he)
  rw [eval_num w (ev a) (ev b) h] at z
  have e : applyAt (w.comp (scalar K)) (l (u*a.eval y)) (l (u*b.eval y)) =
      l.comp (param (u*a.eval y) (u*b.eval y)) := by
    refine hom_ext (fun d => ?_) ?_ ?_ <;> simp [w,scalar,cc,xx,yy,param,applyAt]
  rw [e,RingHom.comp_apply] at z
  have d := congrArg (fun g => g * l u ^ n) z
  dsimp only at d
  rw [mul_assoc,← mul_pow,mul_comm (w c),inv,one_pow,mul_one,zero_mul] at d
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp d)

theorem inv_mod {D : K[X]} {x : K} (h : D.eval x ≠ 0) (n : ℕ) :
    ∃ u : K[X], (X-C x)^n ∣ u*D-1 ∧ u.eval x ≠ 0 := by
  obtain ⟨a,b,he⟩ := (root_coprime h).pow_left (m:=n+1)
  have e : (X-C x)^(n+1) ∣ b*D-1 := ⟨-a,by linear_combination he⟩
  refine ⟨b,(pow_dvd_pow _ (by omega)).trans e,?_⟩
  have en := same_of_dvd e
  rw [eval_mul,eval_one] at en
  exact left_ne_zero_of_mul (en.symm ▸ one_ne_zero : b.eval x * D.eval x ≠ 0)

end Larger

end OddSecants
