import NoFillArithmetic

namespace NoFill
noncomputable section

def spread (W C D : ℝ) := 12*C^2 + W^2*(W^2-1) - 12*W*D

theorem factor {b e a k w c d : ℝ}
    (h : b=k+2*a) (hw : w=2*a+e) (hk : k=2*e ∨ k=2*e-1)
    (hc : c=2*a*b-a^2+b*e)
    (hd : 12*d=e*(12*b^2+e^2-1)+2*b*(4*b^2-1)-2*k*(3*b^2+k^2-1)) :
    4*spread w c d = 2*a*obstruction w e ∧
      ∃ δ : ℤ, 4*c=3*(w+e)^2-4*e^2-4*δ*w := by
  unfold spread obstruction
  rw [hc,hw,h]
  rw [h] at hd
  rcases hk with rfl | rfl
  · constructor
    · linear_combination -4*(2*a+e)*hd
    exact ⟨0,by push_cast;ring⟩
  constructor
  · linear_combination -4*(2*a+e)*hd
  exact ⟨1,by push_cast;ring⟩

structure Frame (b e a k w : ℕ) : Prop where
  total : b=k+2*a
  inner : 1 ≤ a
  odd : e%2=1
  tight : k ≤ 2*e
  weight : w=2*a+e

structure Moments (b e a k w : ℕ) (z c d : ℝ) : Prop where
  width : (w:ℝ) ≤ b-z*b+1
  lower : (e:ℝ)-1 < z*b
  first : c=2*(a:ℝ)*b-(a:ℝ)^2+b*e
  second : 12*d=(e:ℝ)*(12*(b:ℝ)^2+(e:ℝ)^2-1)+2*b*(4*(b:ℝ)^2-1)-
    2*k*(3*(b:ℝ)^2+(k:ℝ)^2-1)
  variance : spread w c d ≤ 0
  exactCase : (b:ℝ)-z*b < w → spread w c d=0 ∧ ∃ j : ℤ, c=w*(j:ℝ)

theorem no_moments {b e a k w : ℕ} {z c d : ℝ} (hz : Rate z)
    (h : Frame b e a k w) (f : Moments b e a k w z c d) : False := by
  obtain ⟨hb,ha,ho,hk,hw⟩ := h
  have h1 : w+e < b+2 := by
    exact_mod_cast (show (w:ℝ)+e<b+2 by linarith only [f.width,f.lower])
  have h2 : (k:ℝ)=2*e ∨ (k:ℝ)=2*e-1 := by
    rcases (show k=2*e ∨ k+1=2*e by omega) with h|h
    · left; exact_mod_cast h
    right
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  have b0 : (b:ℝ)=k+2*(a:ℝ) := by exact_mod_cast hb
  have w0 : (w:ℝ)=2*(a:ℝ)+e := by exact_mod_cast hw
  obtain ⟨i,δ,j⟩ := factor b0 w0 h2 f.first f.second
  have ap : 0 < 2*(a:ℝ) := by positivity
  have ep : 0 < (e:ℝ) := by exact_mod_cast (show 0 < e by omega)
  have ew : (e:ℝ) < w := by linarith only [w0,ap]
  have le : obstruction w e ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ ap
    rw [←i]
    linarith only [f.variance]
  have bw : (b:ℝ) ≤ w+e := by exact_mod_cast (show b ≤ w+e by omega)
  have lt := short_band hz ep ew le
  obtain ⟨j0,u,hu⟩ := f.exactCase (by
    linarith only [lt,mul_le_mul_of_nonneg_right bw (show 0 ≤ 1-z by linarith only [hz.small])])
  rw [hu] at j
  apply obstruction_ne_zero w e (by omega) (by omega) u δ (by linarith only [j])
  apply (mul_eq_zero.mp (i.symm.trans (by rw [j0,mul_zero]))).resolve_left
  exact ap.ne'

end
end NoFill
