import RowScale

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

theorem survives {α : Type} (s : Finset α) (p f : α → ℝ)
    {w : ℝ} (h : (∑ i ∈ s, p i * f i) ≠ 0) :
    (∑ i ∈ s, p i * (w * f i / (∑ j ∈ s, p j * f j))) = w := by
  let d := ∑ i ∈ s, p i * f i
  calc
    _ = ∑ i ∈ s, p i * f i * (w/d) := Finset.sum_congr rfl (fun _ _ => by ring)
    _ = w := by rw [← sum_mul]; exact mul_div_cancel₀ _ h

theorem split_ratio {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ a+b) (hh : a+b ≤ 1/2) :
    (1-a)*(1-b)/(1-c) ≤ 1 + 2*a*b := by
  apply (div_le_iff₀ (show 0 < 1-c by linarith)).mpr
  have h := mul_le_mul_of_nonneg_right (show c ≤ 1/2 by linarith) (mul_nonneg ha hb)
  nlinarith only [hc,h]

theorem split_exp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ a+b) (hh : a+b ≤ 1/2) :
    (1-a)*(1-b)/(1-c) ≤ Real.exp (2*a*b) := by
  exact le_trans (split_ratio ha hb hc hh) (by linarith [Real.add_one_le_exp (2*a*b)])

theorem inverse_growth {a : ℝ} (ha : 0 ≤ a) (hh : a ≤ 1/2) :
    1/(1-a) ≤ 1+2*a := by
  apply (div_le_iff₀ (show 0 < 1-a by linarith)).mpr
  nlinarith

theorem omit_growth {a b : ℝ} (h : b ≤ a) (ha : a ≤ 1/2) :
    (1-b)/(1-a) ≤ 1+2*(a-b) := by
  apply (div_le_iff₀ (show 0 < 1-a by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-2*a by linarith)]

theorem pair_drift {a b j : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hau : a ≤ 1/2) (hbu : b ≤ 1/2) (hj : 0 ≤ j) :
    (1-a-b+j)/((1-a)*(1-b)) ≤ 1+4*j := by
  have h : 1/4 ≤ (1-a)*(1-b) :=
    le_trans (show (1:ℝ)/4 ≤ (1/2)*(1/2) by norm_num)
      (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
  apply (div_le_iff₀ (show 0 < (1-a)*(1-b) by linarith)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h hj, mul_nonneg ha hb]

end RowPacking
