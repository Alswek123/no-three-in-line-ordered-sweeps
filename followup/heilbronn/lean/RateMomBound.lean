import RateMomCoeff

namespace Heil.Mom
noncomputable section
set_option maxHeartbeats 1700000
variable {n B H R K : ℕ} {m β : ℝ}

/-- At fixed board size the fresh-centre cost is independent of β. Increasing β
only changes the cost of a repeated centre. -/
lemma rate_rescale (hn : 1 ≤ n) (hm : 0 ≤ m) (hsmall : m * n ≤ 2)
    (hr : R = ⌊(n:ℝ)^(1/6:ℝ)⌋₊) (hb : β = (n:ℝ)^(-1/200:ℝ))
    (B H K : ℕ) :
    qBudget n B H R K R m β * (n:ℝ)^(1/200:ℝ) ≤ qCoeff B H K := by
  subst R
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np' := lt_of_lt_of_le zero_lt_one np
  have scale := natural_scale hn
  refine le_trans ?_ (scale.qbound hm hsmall B H K)
  have hy : β * (n:ℝ)^(1/200:ℝ) = 1 := by
    rw [hb, ← Real.rpow_add np']
    norm_num
  have ht : (n:ℝ)^(1/200:ℝ) ≤ ((n:ℝ)^(1/30:ℝ))^3 := by
    rw [← Real.rpow_mul_natCast np'.le]
    exact Real.rpow_le_rpow_of_exponent_le np (by norm_num)
  unfold qBudget guardBudget
  rw [add_mul, add_mul]
  apply add_le_add
  · rw [mul_right_comm, mul_assoc _ β, hy, mul_right_comm _ _ (((n:ℝ)^(1/30:ℝ))^3),
      mul_assoc _ ((n:ℝ)^(-1/10:ℝ)), scale.bound]
  · apply mul_le_mul_of_nonneg_left ht
    have hl := Real.log_nonneg np
    unfold dualBudget commonBudget
    positivity

/-- The variable t = n^(1/4200) absorbs each power of log n. Three powers
of t pay for the coefficient, leaving t^18 in the scaled moment budget. -/
theorem qBudget_rate (hn : 1 ≤ n) (hm : 0 ≤ m) (hsmall : m * n ≤ 2)
    (hr : R = ⌊(n:ℝ)^(1/6:ℝ)⌋₊) (hb : β = (n:ℝ)^(-1/200:ℝ))
    (hbnd : (B:ℝ) ≤ Real.log n / 8) (H K : ℕ) :
    qBudget n B H R K R m β * (n:ℝ)^(3/700:ℝ) ≤ qCoeff 525 H K := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np' := lt_of_lt_of_le zero_lt_one np
  let t := (n:ℝ)^(1/4200:ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow np (by norm_num)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hB : (B:ℝ) ≤ (525:ℕ) * t := by
    have h := Real.log_le_sub_one_of_pos ht'
    unfold t at h ⊢
    rw [Real.log_rpow np'] at h
    push_cast
    linarith only [hbnd, h]
  have he : (n:ℝ)^(3/700:ℝ) * t^3 = (n:ℝ)^(1/200:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast np'.le, ← Real.rpow_add np']
    norm_num
  apply le_of_mul_le_mul_right _ (pow_pos ht' 3)
  rw [mul_assoc, he]
  exact (rate_rescale hn hm hsmall hr hb B H K).trans (qCoeff_growth ht hB H K)

end
end Heil.Mom
