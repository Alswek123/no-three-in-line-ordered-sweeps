import RateMomBound

namespace Heil.Mom
open Filter
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
variable {n B H R : ℕ} {m β δ : ℝ}

/-- A fixed threshold, independent of the board and the current determinant bound. -/
def rateRequired (H : ℕ) (δ : ℝ) :=
  10000 * qConst 1400 * (qCoeff 525 H 1400 / (δ / 2)) ^ 1400

lemma rate_factor (hn : 1 ≤ n) (b a : ℝ) :
    (n:ℝ)^4 * (a * (b / (δ/2))^1400) * (10000*n) * n =
      10000 * a * (b * (n:ℝ)^(3/700:ℝ) / (δ/2))^1400 := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have he : ((n:ℝ)^(3/700:ℝ))^1400 = (n:ℝ)^6 := by
    rw [← Real.rpow_mul_natCast np.le, ← Real.rpow_natCast (n:ℝ) 6]
    norm_num
  rw [div_pow b, div_pow (b * _), mul_pow b, he]
  ring

theorem haltCost_rate (hn : 1 ≤ n) (hm : 0 ≤ m) (hsmall : m * n ≤ 2)
    (hr : R = ⌊(n:ℝ)^(1/6:ℝ)⌋₊) (hb : β = (n:ℝ)^(-1/200:ℝ))
    (hbnd : (B:ℝ) ≤ Real.log n / 8) (hd : 0 < δ)
    (hs : rateRequired H δ ≤ n) :
    haltCost n B H R 1400 m β δ ≤ 1 / (10000 * n) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have hb' : 0 ≤ β := by rw [hb]; positivity
  have hq := qBudget_nonneg B H R 1400 R hn hm hb'
  have hc : 0 ≤ qConst 1400 := (Real.exp_pos _).le
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ np
  refine le_trans ?_ (hs.trans (one_mul _).symm.le)
  rw [haltCost, rate_factor hn, rateRequired]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (qBudget_rate hn hm hsmall hr hb hbnd H 1400)
    (by positivity)

theorem eventually_rateRequired (H : ℕ) (δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, rateRequired H δ ≤ n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

end
end Heil.Mom
