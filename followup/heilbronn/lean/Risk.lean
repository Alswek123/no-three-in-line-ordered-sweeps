import RiskSum

namespace Heil
open Filter
noncomputable section
variable {n : ℕ}

theorem badPairs_bound (B : ℕ) (v : Site n) :
    ((badPairs B v).card : ℝ) ≤
      (n:ℝ)^2 * (61/100 * (Real.log n + (1 + Real.log 200)) + 4 + 8*B) := by
  apply (Risk.total_bound B v).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hn := Nat.zero_lt_of_lt v.1.isLt
  linarith only [Risk.tot_bound hn,Nat.cast_nonneg (α:=ℝ) B]

theorem eventually_badPairs (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Site n,
      (1001 / (1000 * (n:ℝ)))^2 * ((badPairs B v).card : ℝ) ≤ 7/10 * Real.log n := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop
    (100 * (1 + Real.log 200 + 4 + 8*B)))] with n h v
  have hn := Nat.zero_lt_of_lt v.1.isLt
  apply (mul_le_mul_of_nonneg_left (badPairs_bound B v) (sq_nonneg (1001/(1000*(n:ℝ))))).trans
  rw [←mul_assoc,←mul_pow,show 1001/(1000*(n:ℝ))*n = (1001/1000:ℝ) by field_simp; ring]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) B,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 200)]

end
end Heil

