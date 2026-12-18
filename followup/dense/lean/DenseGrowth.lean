import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace Dense
open Filter

lemma log_board {P q r : ℕ} (hr : 1 ≤ r) (hq : 0 < q) (hi : q ≤ 2^(r^2)) (hu : P ≤ 8*q) :
    Real.log ↑(P^2 + q^2) ≤ 66 * (r:ℝ)^2 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hi' : (q:ℝ) ≤ 2^(r^2) := by exact_mod_cast hi
  have bound : (↑(P^2+q^2) : ℝ) ≤ 65 * (q:ℝ)^2 := by
    exact_mod_cast (show P^2 + q^2 ≤ 65*q^2 by
      have := Nat.pow_le_pow_left hu 2
      nlinarith only [this])
  have logq : Real.log (q:ℝ) ≤ (r:ℝ)^2 := by
    have t := Real.log_le_log hq' hi'
    rw [Real.log_pow,Nat.cast_pow] at t
    have e : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact t.trans (mul_le_of_le_one_right (sq_nonneg _) e)
  have log65 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 65)
  refine (Real.log_le_log (by positivity) bound).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  nlinarith only [hr',log65,logq]

theorem growth (d : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ r : ℕ in atTop, 260*C*(264*(r:ℝ)^2)^d < ((3/2:ℝ)^r - 1)/4 := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2*d) (by norm_num : (1:ℝ) < 3/2)
  have hpos : 0 < 1040*C*264^d + 1 := by positivity
  filter_upwards [h.eventually (gt_mem_nhds (one_div_pos.mpr hpos)), eventually_ge_atTop 1]
    with r e hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have low : (1:ℝ) ≤ (r:ℝ)^(2*d) := one_le_pow₀ hr'
  have large : (r:ℝ)^(2*d) * (1040*C*264^d + 1) < 1 * (3/2:ℝ)^r :=
    (div_lt_div_iff₀ (by positivity) hpos).mp e
  rw [mul_pow, ← pow_mul]
  linarith only [large,low]

end Dense
