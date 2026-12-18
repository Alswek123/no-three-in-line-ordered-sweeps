import RateGeoHigh

namespace Heil
open Filter Finset
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

theorem rate_geo_high_remainder_eq (A x : ℝ) (hx : 0 < x) :
    x^2*(2*(A * x ^ (-1/200:ℝ))^2000) =
      2*(A)^2000 * x ^ (-(8:ℝ)) := by
  rw [mul_pow A,←Real.rpow_mul_natCast hx.le,
    show (-1/200:ℝ)*(↑(2000:ℕ):ℝ) = -(10:ℝ) by norm_num]
  have e : x^2*x^(-(10:ℝ)) = x^(-(8:ℝ)) := by
    rw [←Real.rpow_natCast x 2,←Real.rpow_add hx]
    norm_num
  calc
    _ = 2*(A)^2000*(x^2*x^(-(10:ℝ))) := by ring
    _ = _ := by rw [e]

theorem eventually_rate_geo_high_remainder (A : ℝ) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^2*(2*(A*(n:ℝ)^(-1/200:ℝ))^2000) ≤ 1/20000 := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^(-(8:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 8)).comp tendsto_natCast_atTop_atTop
  have u := t.const_mul (2*(A)^2000)
  rw [mul_zero] at u
  filter_upwards [eventually_gt_atTop (0:ℕ),u.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/20000))] with n hn hu
  rw [rate_geo_high_remainder_eq A _ (by positivity)]
  exact hu

theorem eventually_rate_high_loss :
    ∀ᶠ n : ℕ in atTop, ∀ v : Site n,
    (∑ L ∈ highPencil v (10^60),
      2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+2000*((n:ℝ)^(-1/200:ℝ)))/((1/10^10)/4))^2000) ≤
      1/10000 := by
  filter_upwards [eventually_rate_geo_high_remainder (10^15)] with n hn v
  apply (rate_geo_high_sum (H:=10^60) le_rfl v
    (show 0 ≤ (n:ℝ)^(-1/200:ℝ) by positivity)).trans
  exact (add_le_add le_rfl hn).trans (by norm_num)

theorem eventually_rate_low_loss :
    ∀ᶠ n : ℕ in atTop, ∀ v : Site n,
    (∑ L ∈ lowBuckets v (10^60),
      2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+2000*((n:ℝ)^(-1/200:ℝ)))/(3/4))^2000) ≤
      1/10000 := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^(-1/200:ℝ)) atTop (𝓝 0) := by
    rw [show (-1/200:ℝ) = -(1/200:ℝ) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/200:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 100,t.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/100000))] with n hn hb v
  exact geo_low_loss v hn (by positivity) hb

end
end Heil
