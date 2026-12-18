import GeoHighLoss

namespace Heil
open Filter Finset
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

theorem geo_high_remainder_eq (x : ℝ) (hx : 0 < x) :
    x^2*(2*(10^13 * x ^ (-1/10:ℝ))^80) =
      2*(10^13)^80 * x ^ (-(6:ℝ)) := by
  rw [mul_pow (10^13:ℝ),←Real.rpow_mul_natCast hx.le,
    show (-1/10:ℝ)*(↑(80:ℕ):ℝ) = -(8:ℝ) by norm_num]
  have e : x^2*x^(-(8:ℝ)) = x^(-(6:ℝ)) := by
    rw [←Real.rpow_natCast x 2,←Real.rpow_add hx]
    norm_num
  calc
    _ = 2*(10^13)^80*(x^2*x^(-(8:ℝ))) := by ring
    _ = _ := by rw [e]

theorem eventually_geo_high_remainder : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^2*(2*(10^13*(n:ℝ)^(-1/10:ℝ))^80) ≤ 1/20000 := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^(-(6:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 6)).comp tendsto_natCast_atTop_atTop
  have u := t.const_mul (2*(10^13)^80)
  rw [mul_zero] at u
  filter_upwards [eventually_gt_atTop (0:ℕ),u.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/20000))] with n hn hu
  rw [geo_high_remainder_eq _ (by positivity)]
  exact hu

theorem eventually_high_loss :
    ∀ᶠ n : ℕ in atTop, ∀ v : Site n,
    (∑ L ∈ highPencil v (10^60),
      2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+80*((n:ℝ)^(-1/10:ℝ)))/((1/10^10)/4))^80) ≤
      1/10000 := by
  filter_upwards [eventually_geo_high_remainder] with n hn v
  apply (geo_high_sum (H:=10^60) le_rfl v
    (show 0 ≤ (n:ℝ)^(-1/10:ℝ) by positivity)).trans
  exact (add_le_add le_rfl hn).trans (by norm_num)

end
end Heil
