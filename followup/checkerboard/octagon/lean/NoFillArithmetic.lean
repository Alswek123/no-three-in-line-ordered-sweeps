import NoFillRate

namespace NoFill
noncomputable section

def obstruction (w e : ℝ) : ℝ :=
  -w^3+11*w^2*e+5*w*e^2-3*e^3+4*w

theorem short_band {w e z : ℝ} (hz : Rate z) (he : 0 < e) (hw : e < w)
    (h : obstruction w e ≤ 0) : (w+e)*(1-z) < w := by
  by_contra! heq
  have hw0 : 0 < w := by linarith only [he,hw]
  have h1 : 0 ≤ e-z*(w+e) := by linarith only [heq]
  have h2 : 0 < 14*(w+e)-20*(e+z*(w+e)) := by
    linarith only [hw,he,mul_lt_mul_of_pos_right hz.small (show 0 < w+e by positivity)]
  have h3 : 0 < 14*(w+e)^2-20*(e+z*(w+e))*(w+e)
      +4*(e^2+e*z*(w+e)+(z*(w+e))^2) := by
    have hp := hz.pos
    linarith only [mul_pos h2 (show 0 < w+e by positivity),
      show 0 < 4*(e^2+e*z*(w+e)+(z*(w+e))^2) by positivity]
  have h4 := mul_nonneg h1 h3.le
  have r := hz.root
  unfold cubic at r
  unfold obstruction at h
  linarith only [h4,congrArg (· * (w+e)^3) r,h,hw0]

private theorem impossible_divisor (w : ℕ) (h1 : w ≥ 3) (h2 : w%2=1)
    (h3 : (w:ℤ) ∣ 16) : False := by
  have h : w ∣ (2:ℕ)^4 := by
    rw [show (2:ℕ)^4=16 by decide]
    exact_mod_cast h3
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp h
  interval_cases i <;> norm_num at *

private theorem no_integral_root (w e l : ℤ) (hw : 0 < w) (hel : e^2=w*l)
    (hf : -w^3+11*w^2*e+5*w*e^2-3*e^3+4*w=0) : w ∣ 16 := by
  let t := w-11*e-5*l
  have h : 4=w*t+3*e*l := by
    apply mul_left_cancel₀ hw.ne'
    unfold t
    linear_combination hf-(5*w-3*e)*hel
  refine ⟨t*(4+3*e*l)+9*l^3,?_⟩
  linear_combination (4+3*e*l)*h+9*l^2*hel

theorem obstruction_ne_zero (w e : ℕ) (hw : 3 ≤ w) (ho : w%2=1)
    (z d : ℤ) (hc : 4*(w:ℝ)*z=3*((w:ℝ)+e)^2-4*(e:ℝ)^2-4*d*w) :
    obstruction w e ≠ 0 := by
  intro heq
  unfold obstruction at heq
  have hf : -(w:ℤ)^3+11*(w:ℤ)^2*e+5*(w:ℤ)*e^2-3*(e:ℤ)^3+4*(w:ℤ)=0 := by
    exact_mod_cast heq
  let l : ℤ := 3*w+6*e-4*d-4*z
  have hl : (e:ℤ)^2=(w:ℤ)*l := by
    have hr : (e:ℝ)^2=(w:ℝ)*(3*w+6*e-4*d-4*z) := by linarith only [hc]
    unfold l
    exact_mod_cast hr
  exact impossible_divisor w hw ho (no_integral_root _ _ _ (by omega) hl hf)

end
end NoFill
