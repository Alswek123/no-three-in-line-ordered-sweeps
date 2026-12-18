import MaxRateParams

namespace MCap

lemma half_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

lemma log_scale (s : ℕ) (hs : 64000 ≤ s) : 1 ≤ Real.log s := by
  have b : (2:ℝ)^2 ≤ s := by exact_mod_cast (show 2^2 ≤ s by omega)
  have h := Real.log_le_log (by norm_num) b
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith [half_log_two]

lemma rate_log_lower {s p n : ℕ} (hs : 64000 ≤ s) (f : Frame p n) (pp : quota s ≤ p) :
    Real.log s ≤ Real.log (Real.log n) := by
  have hi : (2:ℝ)^(50*s) ≤ n := by
    have a : 2 ≤ scaleBase s := by unfold scaleBase; nlinarith
    exact_mod_cast ((Nat.pow_le_pow_left a (50*s)).trans pp).trans f.p_le
  have g := Real.log_le_log (by positivity) hi
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at g
  apply Real.log_le_log (by exact_mod_cast (by omega : 0<s))
  nlinarith only [g,half_log_two, (Nat.cast_nonneg s : (0:ℝ) ≤ s)]


lemma log_upper_pow {s p t : ℕ} (hp : 0 < p) (c : p ≤ (s^3)^t) :
    Real.log p ≤ (t:ℝ)*(3*Real.log s) := by
  have v : (p:ℝ) ≤ ((s:ℝ)^3)^t := by exact_mod_cast c
  have g := Real.log_le_log (Nat.cast_pos.mpr hp) v
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at g
  exact g

lemma frame_log {p n : ℕ} (f : Frame p n) :
    Real.log n ≤ 64000 + 3*Real.log p := by
  have hp := f.pos
  have e : (n:ℝ) ≤ 64000*(p:ℝ)^3 := by exact_mod_cast f.hi
  refine (Real.log_le_log (Nat.cast_pos.mpr f.npos) e).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64000)]

lemma frame_log_scale {s p n : ℕ} (hs : 64000 ≤ s) (f : Frame p n)
    (g : Real.log p ≤ (↑(50*(s+1):ℕ):ℝ)*(3*Real.log s)) :
    Real.log n ≤ 500*s*Real.log s := by
  have sr : (64000:ℝ) ≤ s := by exact_mod_cast hs
  have l := log_scale s hs
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at g
  nlinarith only [g,frame_log f,sr,l]

lemma rate_log_upper {s p n : ℕ} (hs : 64000 ≤ s) (f : Frame p n) (up : p < quota (s+1)) :
    Real.log n ≤ 500*s*Real.log s := by
  have sb : scaleBase (s+1) ≤ s^3 := by
    unfold scaleBase
    calc
      _ ≤ 200*(2*s)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 800*s^2 := by ring
      _ ≤ s*s^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact frame_log_scale hs f
    (log_upper_pow f.pos (up.le.trans (Nat.pow_le_pow_left sb (50*(s+1)))))

end MCap
