import RowDef
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace RowPacking

set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
open Finset

def quad (x : ℝ) := 1 + x + x^2

theorem quad_pos (x : ℝ) : 0 < quad x := by
  unfold quad
  nlinarith [sq_nonneg (x + 1/2)]

theorem quad_exp {x : ℝ} (h : x ≤ 1) : Real.exp x ≤ quad x := by
  unfold quad
  by_cases hn : -1 ≤ x
  · have hu := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := x)
      (abs_le.mpr ⟨hn,h⟩))).2
    linarith
  · have hx : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith

theorem quad_factor {x m v : ℝ} (hx : x ≤ 1) (h : 0 < 1 + m + v) :
    Real.exp (x - (m + v)) ≤ quad x / (1 + m + v) := by
  have hd : 1 + m + v ≤ Real.exp (m+v) := by linarith [Real.add_one_le_exp (m+v)]
  rw [Real.exp_sub]
  exact div_le_div₀ (quad_pos x).le (quad_exp hx) h hd

theorem quad_product {ι : Type} (s : Finset ι) (x m v : ι → ℝ)
    (hx : ∀ i ∈ s, x i ≤ 1) (h : ∀ i ∈ s, 0 < 1 + m i + v i) :
    Real.exp ((∑ i ∈ s, x i) - ((∑ i ∈ s, m i) + (∑ i ∈ s, v i))) ≤
      ∏ i ∈ s, (quad (x i) / (1 + m i + v i)) := by
  rw [← sum_add_distrib, ← sum_sub_distrib, Real.exp_sum]
  exact prod_le_prod (fun i _ => (Real.exp_pos _).le)
    (fun i hi => quad_factor (hx i hi) (h i hi))

end RowPacking
