import GeoBucket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Heil
open Filter Finset
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {n : ℕ} {v : Site n} {L : Finset (Site n)}

theorem geo_low_scalar (hn : 100 ≤ n) (hL : L.card ≤ n/2 + 1)
    {β : ℝ} (hb : β ≤ 1/100000) :
    ((L.card:ℝ)*(1001/(1000*(n:ℝ)))+2000*β)/(3/4) ≤ 3/4 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h : 2*(L.card:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast (show 2*L.card ≤ n+2 by omega)
  have e : (L.card:ℝ)*(1001/(1000*(n:ℝ))) ≤ 52/100 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem geo_low_numeric :
    (((2*(10^60:ℕ)+1)^2*2:ℕ):ℝ) * (2*(3/4:ℝ)^2000) ≤ 1/10000 := by
  have h : (3/4:ℝ)^2000 ≤ (1/10:ℝ)^200 := by
    rw [show 2000 = 10*200 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ (((2*(10^60:ℕ)+1)^2*2:ℕ):ℝ) by positivity)).trans
  norm_num

theorem geo_low_loss (v : Site n) (hn : 100 ≤ n) {β : ℝ} (hp : 0 ≤ β) (hb : β ≤ 1/100000) :
    (∑ L ∈ lowBuckets v (10^60),
      2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+2000*β)/(3/4))^2000) ≤ 1/10000 := by
  apply le_trans _ geo_low_numeric
  apply le_trans (b:=∑ _L ∈ lowBuckets v (10^60), 2*(3/4:ℝ)^2000)
  · apply sum_le_sum
    intro L hL
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) (geo_low_scalar hn (lowBuckets_size hL) hb) _
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lowBuckets_card _ _)) (by positivity)

theorem eventually_low_loss :
    ∀ᶠ n : ℕ in atTop, ∀ v : Site n,
    (∑ L ∈ lowBuckets v (10^60),
      2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+2000*((n:ℝ)^(-1/10:ℝ)))/(3/4))^2000) ≤
      1/10000 := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^(-1/10:ℝ)) atTop (𝓝 0) := by
    rw [show (-1/10:ℝ) = -(1/10:ℝ) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/10:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 100,t.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/100000))] with n hn hb v
  exact geo_low_loss v hn (by positivity) hb

end
end Heil
