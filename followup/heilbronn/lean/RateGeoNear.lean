import RiskNear

namespace Heil.Risk
open Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

/-- The radius already dominates the logarithmic cutoff on every nonempty board. -/
theorem rate_B_le_R {n : ℕ} (hn : 0 < n) :
    ⌊Real.log n/8⌋₊ ≤ ⌊(n:ℝ)^(1/6:ℝ)⌋₊ := by
  have pos : (0:ℝ) < n := by positivity
  have t := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos pos (1/6:ℝ))
  rw [Real.log_rpow pos] at t
  exact Nat.floor_mono (by linarith [Real.rpow_pos_of_pos pos (1/6:ℝ)])

theorem eventually_rate_B_le_R :
    ∀ᶠ n : ℕ in atTop, ⌊Real.log n/8⌋₊ ≤ ⌊(n:ℝ)^(1/6:ℝ)⌋₊ :=
  (eventually_gt_atTop (0:ℕ)).mono (fun _ h => rate_B_le_R h)

/-- Uniform control of the proximity loss for every cutoff at most the radius. -/
theorem eventually_rate_nearRoom_all (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, B ≤ ⌊(n:ℝ)^(1/6:ℝ)⌋₊ → nearRoom B C n := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), t.eventually (eventually_ge_atTop (180000*|C|))]
    with n hn h B hB
  have pn : (0:ℝ) < n := by positivity
  let x : ℝ := (n:ℝ)^(1/6:ℝ)
  have hx : 1 ≤ x :=
    Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn) (by norm_num)
  have hb : (B:ℝ) ≤ x :=
    (Nat.cast_le.mpr hB).trans (Nat.floor_le (by positivity))
  have e : x^2*x = (n:ℝ)^(1/2:ℝ) := by
    rw [←pow_succ,show x = (n:ℝ)^(1/6:ℝ) by rfl,←Real.rpow_mul_natCast pn.le]
    norm_num
  unfold nearRoom
  calc
    _ ≤ 20000*(2*(B:ℝ)+1)^2*|C| :=
      mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
    _ ≤ 20000*(3*x)^2*|C| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg C)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (show 2*(B:ℝ)+1 ≤ 3*x by linarith) 2) (by norm_num)
    _ = x^2*(180000*|C|) := by ring
    _ ≤ x^2*x := mul_le_mul_of_nonneg_left h (sq_nonneg x)
    _ = _ := e

theorem eventually_rate_nearRoom (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, nearRoom ⌊Real.log n/8⌋₊ C n := by
  filter_upwards [eventually_rate_nearRoom_all C,eventually_rate_B_le_R] with n h le
  exact h _ le

end
end Heil.Risk
