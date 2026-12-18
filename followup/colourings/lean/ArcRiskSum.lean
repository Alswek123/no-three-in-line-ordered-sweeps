import ArcBlocks
import ArcDivisors

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section

def gapKernel (x : ℝ) (n a b : ℕ) :=
  f (x-(a:ℝ)/n)*f (x-(b:ℝ)/n) / ((n:ℝ)*a)

def gapRisk (x : ℝ) (n X : ℕ) :=
  triSum X (fun a b => gapKernel x n a b * (Nat.gcd a b:ℝ))

lemma gap_to_blocks (x : ℝ) {n X : ℕ} (pn : 0 < n) (xn : X ≤ n) :
    gapRisk x n X = gridSum x n X := by
  unfold gapRisk gridSum
  rw [exchange _ xn]
  apply sum_congr rfl
  intro d hd
  have dp : 0 < d := (mem_Icc.mp hd).1
  unfold block triSum
  rw [←mul_assoc,mul_sum]
  apply sum_congr rfl
  intro j hj
  have jp : 0 < j := (mem_Icc.mp hj).1
  simp only [div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  unfold gapKernel weight
  simp only [Nat.cast_mul]
  rw [show (d:ℝ)*j/n = j*((d:ℝ)*(n:ℝ)⁻¹) by ring,
      show (d:ℝ)*k/n = k*((d:ℝ)*(n:ℝ)⁻¹) by ring]
  field_simp
  ring

theorem gap_cap {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) {n X : ℕ}
    (pn : 0 < n) (xn : X ≤ n) (up : (X:ℝ)/n ≤ x) :
    (2001/2000:ℝ)^2 * gapRisk x n X ≤
      999/1000 * (Real.log n + (1+Real.log 200)) + 13 := by
  rw [gap_to_blocks x pn xn]
  have t : 0 ≤ tot n := sum_nonneg (fun _ _ => by unfold weight; positivity)
  have h := (block_sum hi pn up).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (upper_J lo hi) (by norm_num : (0:ℝ) ≤ 2)) t) 12)
  have g : 0 ≤ Real.log n + (1+Real.log 200) := by
    have v := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast pn)
    have w := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 200)
    linarith
  linarith only [h,tot_bound pn,g]


end
end ArcColour
