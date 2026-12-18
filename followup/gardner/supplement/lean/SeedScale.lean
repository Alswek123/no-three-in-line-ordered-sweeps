import SeedLaw

/-!
A quantitative planting threshold. The exponential saving in the shadow
and the cost of conflicts can be requested with any fixed coefficient.
-/
namespace Planting

open Fifths Finset Real
noncomputable section

variable {N m k z E : ℕ} {A C : ℝ} {T : Finset Site}

lemma small_rate (p : 0 < N) (c : 0 < C) (h : exp (exp (10*C)) ≤ N) :
    0 ≤ rate N ∧ 10*C*rate N ≤ log N := by
  have a := log_le_log (exp_pos _) h
  rw [log_exp] at a
  have b := log_le_log (exp_pos _) a
  rw [log_exp] at b
  have g : 0 < log (log N) := lt_of_lt_of_le (by positivity) b
  have n := Fifths.log_nn p
  unfold rate
  refine ⟨div_nonneg n g.le, ?_⟩
  rw [← mul_div_assoc]
  exact (div_le_iff₀ g).mpr ((mul_le_mul_of_nonneg_right b n).trans_eq (mul_comm ..))

lemma seed_padding (p : 0 < N) (small : 10*C*rate N ≤ log N)
    (t : (k:ℝ) ≤ (N:ℝ)^((4:ℝ)/5) * exp (-C*rate N)) :
    (↑(max k (Nat.sqrt N)):ℝ) ≤ (N:ℝ)^((4:ℝ)/5) * exp (-C*rate N) := by
  rw [Nat.cast_max]
  refine max_le t (le_trans (b:=(N:ℝ)^((1:ℝ)/2)) ?_ ?_)
  · apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/2*↑(2:ℕ) = 1 by norm_num,Real.rpow_one]
    exact_mod_cast Nat.sqrt_le' N
  · rw [← log_le_log_iff (by positivity) (by positivity),log_rpow (by positivity),
      log_mul (by positivity) (by positivity),log_rpow (by positivity),log_exp]
    linarith only [small,Fifths.log_nn p]

lemma shadow_scale (p : 0 < N) (a : 0 ≤ A) (w : Window N m) (pm : 8 ≤ m)
    (r : 0 ≤ rate N) (big : (E:ℝ)+A+4 ≤ C)
    (f : z^4 ≤ base m^E * k^5 * N^4)
    (t : (k:ℝ) ≤ (N:ℝ)^((4:ℝ)/5) * exp (-C*rate N)) :
    (z:ℝ) ≤ (N:ℝ)^2 * exp (-A*rate N) := by
  have bh : 0 < base m := lt_of_lt_of_le (by decide) (base_two m)
  by_cases h : z = 0
  · rw [h,Nat.cast_zero]
    positivity
  have zp := Nat.pos_of_ne_zero h
  have kp : 0 < k := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, zero_pow (by decide : 5 ≠ 0),mul_zero,zero_mul] at f
    exact (not_le.mpr (pow_pos zp 4)) f
  have y := log_le_log (show 0 < (↑(z^4:ℕ):ℝ) by positivity) (Nat.cast_le.mpr f)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at y
  push_cast at y
  have v := log_le_log (by positivity) t
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),log_exp] at v
  have g := mul_le_mul_of_nonneg_left (w.rate_bound pm) (Nat.cast_nonneg (α:=ℝ) E)
  have e : 4*(E:ℝ)+4*A ≤ 5*C := by
    linarith only [big,a,Nat.cast_nonneg (α:=ℝ) E]
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp]
  push_cast
  linarith only [y,v,g,mul_le_mul_of_nonneg_right e r]

lemma seed_count_scale (p : 0 < N) (w : Window N m) (pm : 8 ≤ m)
    (r : 0 ≤ rate N) (big : A+4 ≤ C)
    (t : (k:ℝ) ≤ (N:ℝ)^((4:ℝ)/5) * exp (-C*rate N)) :
    (k:ℝ) * (↑(bits m 8)+1) ≤ N * exp (-A*rate N) := by
  have b : (↑(bits m 8):ℝ)+1 ≤ base m := by exact_mod_cast (w.bits_le pm).2
  have bh : 0 < base m := lt_of_lt_of_le (by decide) (base_two m)
  refine (mul_le_mul t b (by positivity) (by positivity)).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_exp, log_rpow (by positivity)]
  linarith only [w.rate_bound pm,mul_le_mul_of_nonneg_right big r,Fifths.log_nn p]

end
end Planting
