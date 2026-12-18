import GeoLowLoss

namespace Heil
open Filter Finset
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {n H : ℕ} {v : Site n} {L : Finset (Site n)}

theorem geo_high_fraction (large : 10^60 ≤ H) (hl : L ∈ highPencil v H) :
    (10:ℝ)^11 * ((L.card:ℝ)/n) ≤ 1 := by
  obtain ⟨j,hvj,hh,rfl⟩ := highPencil_mem.mp hl
  apply (mul_le_mul_of_nonneg_left (geo_line_fraction hvj)
    (show (0:ℝ) ≤ 10^11 by positivity)).trans
  have hp := height_pos hvj
  have h : (10:ℝ)^60 < height v j := by exact_mod_cast (lt_of_le_of_lt large hh)
  rw [←mul_div_assoc,div_le_one (by positivity)]
  linarith

theorem geo_high_scalar {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hs : 10^11*x ≤ 1) :
    2*((1001/1000*x + 80*b) / ((1/10^10)/4))^80 ≤
      2*(10^11)^4*x^4 + 2*(10^13*b)^80 := by
  rcases le_total (80*b) (1001/1000*x) with le|le
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_assoc,←mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (pow_le_pow_left₀ (by positivity)
      (show (1001/1000*x + 80*b) / ((1/10^10)/4) ≤ 10^11*x by linarith) 80).trans
    exact pow_le_pow_of_le_one (by positivity) hs (by norm_num)
  · apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem geo_high_split (large : 10^60 ≤ H) {β : ℝ} (hb : 0 ≤ β) (hl : L ∈ highPencil v H) :
    2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+80*β)/((1/10^10)/4))^80 ≤
      2*(10^11)^4*((L.card:ℝ)/n)^4 + 2*(10^13*β)^80 := by
  rw [show (L.card:ℝ)*(1001/(1000*(n:ℝ))) = 1001/1000*((L.card:ℝ)/n) by ring]
  exact geo_high_scalar (by positivity) hb (geo_high_fraction large hl)

theorem geo_high_sum (large : 10^60 ≤ H) (v : Site n) {β : ℝ} (hb : 0 ≤ β) :
    (∑ L ∈ highPencil v H,
      2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+80*β)/((1/10^10)/4))^80) ≤
      1/20000 + (n:ℝ)^2*(2*(10^13*β)^80) := by
  apply (sum_le_sum (fun _ h => geo_high_split large hb h)).trans
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · have h := highPencil_four (H:=H) v (lt_of_lt_of_le (by positivity) large)
    apply (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2*(10^11)^4 by positivity)).trans
    have eh : (10:ℝ)^60 ≤ H := by exact_mod_cast large
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 96) (by positivity) eh) (show (0:ℝ) ≤ 2*(10^11)^4 by positivity)).trans
    norm_num
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [sq]
    exact_mod_cast highPencil_card v H

end
end Heil

