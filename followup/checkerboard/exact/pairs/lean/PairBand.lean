import PairRatio

namespace PairTest
noncomputable section

theorem hpp : (H:ℝ) = P*(P:ℝ) := by simp [H]

structure Match (s : Band) (t d z : ℝ) : Prop where
  ok : s.check = true
  unit : |z| ≤ 1
  point : (P:ℝ)*t = s.a+s.b*z
  sep : 0 ≤ d
  curve : 12*t*(1-t)*(d^2-1) = 1

theorem abs_four {z : ℝ} (hz : |z| ≤ 1) (a b c d e : ℝ) :
    |a+b*z+c*z^2+d*z^3+e*z^4| ≤ |a|+|b|+|c|+|d|+|e| := by
  have h (t : ℝ) (n : ℕ) : |t*z^n| ≤ |t| := by
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg t) (pow_le_one₀ (abs_nonneg z) hz)
  apply le_trans (abs_add_le _ _)
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (abs_quad hz _ _ _) (h _ _))) (h _ _)

def width (s : Band) (z : ℝ) := (s.a:ℝ) + s.b*z
def fit (s : Band) (z : ℝ) := (s.u:ℝ) + s.v*z
def factor (s : Band) (z : ℝ) := 12 * width s z * (P-width s z)

variable {s : Band} {t d z : ℝ}

theorem residual (s : Band) {z : ℝ} (hz : |z| ≤ 1) :
    |factor s z * ((fit s z)^2-H) - H*(H:ℝ)| ≤ (s.gapRem:ℝ) := by
  let p := 12*(s.a:ℝ)*(P-s.a)
  let q := 12*(s.b:ℝ)*(P-2*(s.a:ℝ))
  let r := -12*(s.b:ℝ)*s.b
  let f := (s.u:ℝ)*s.u-H
  let g := 2*(s.u:ℝ)*s.v
  let i := (s.v:ℝ)*s.v
  have e : factor s z * ((fit s z)^2-H) - H*(H:ℝ) =
      p*f-H*(H:ℝ)+(p*g+q*f)*z+(p*i+q*g+r*f)*z^2+(q*i+r*g)*z^3+(r*i)*z^4 := by
    unfold p q r f g i factor fit width
    ring
  rw [e]
  simp only [Band.gapRem,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,cast_ia]
  have h := abs_four hz (p*f-H*(H:ℝ)) (p*g+q*f) (p*i+q*g+r*f) (q*i+r*g) (r*i)
  simpa only [p,q,r,f,g,i,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using h

theorem Match.gapPos (h : Match s t d z) : 0 < s.gapLow := by
  obtain ⟨_,a,b,c⟩ := of_decide_eq_true h.ok
  exact mul_pos (mul_pos (mul_pos (by decide) (by omega)) (by omega)) (by omega)

theorem Match.low (h : Match s t d z) :
    (s.gapLow:ℝ) ≤ factor s z * (fit s z + P*d) := by
  obtain ⟨b₀,a₀,y₀,v₀⟩ := of_decide_eq_true h.ok
  have b : 0 ≤ (s.b:ℝ) := by exact_mod_cast b₀
  have a : (s.b:ℝ) < s.a := by exact_mod_cast a₀
  have y : (s.a:ℝ)+s.b < P := by exact_mod_cast y₀
  have v : |(s.v:ℝ)| < s.u := by
    have h' : (ia s.v:ℝ) < s.u := by exact_mod_cast v₀
    simpa using h'
  have wb := abs_z h.unit s.b
  rw [abs_of_nonneg b] at wb
  have x₁ : (s.a:ℝ)-s.b ≤ width s z := by unfold width; linarith [(abs_le.mp wb).1]
  have x₂ : (P:ℝ)-s.a-s.b ≤ P-width s z := by unfold width; linarith [(abs_le.mp wb).2]
  have x₃ : (s.u:ℝ)-|(s.v:ℝ)| ≤ fit s z + P*d := by
    unfold fit
    linarith [(abs_le.mp (abs_z h.unit s.v)).1,mul_nonneg ppos.le h.sep]
  have p₁ : 0 ≤ width s z := by linarith
  have p₂ : 0 ≤ (P:ℝ)-width s z := by linarith
  simp only [Band.gapLow,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,cast_ia,factor]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left x₁ (by norm_num)) x₂ (by linarith)
    (by positivity)) x₃ (by linarith) (by positivity)

theorem Match.error (h : Match s t d z) :
    |P*d - fit s z| ≤ (s.error:ℝ) := by
  have hlow : (0:ℝ) < s.gapLow := by exact_mod_cast h.gapPos
  have hr := residual s h.unit
  have hw : width s z = P*t := h.point.symm
  have he : factor s z * ((P*d)^2-H) = H*(H:ℝ) := by
    unfold factor
    rw [hw,hpp]
    linear_combination (P:ℝ)^4*h.curve
  have eq : factor s z*(fit s z+P*d)*(P*d-fit s z) =
      -(factor s z*((fit s z)^2-H)-H*(H:ℝ)) := by
    linear_combination he
  have hpos := hlow.trans_le h.low
  apply le_of_mul_le_mul_left _ hlow
  refine le_trans (mul_le_mul_of_nonneg_right h.low (abs_nonneg _)) ?_
  rw [← abs_of_pos hpos,← abs_mul,eq,abs_neg]
  exact hr.trans (div_ceil _ _ h.gapPos)

end
end PairTest
