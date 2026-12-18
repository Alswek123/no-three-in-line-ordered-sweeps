import GridEnergy
import Mathlib.Data.Real.Basic

namespace GridDensity
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000


/-- Necessary estimate for both edge bands together, after multiplication
  by the board scaling factor. The last parameter is outside mass. -/
def Bands (h C U : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → 2*x ≤ h → (4-h*C)*x - C*x^2 ≤ U

theorem area_bound (h C U x : ℝ)
    (inside outside : ℝ)
    (fill : 4*x ≤ inside + outside)
    (cov : inside ≤ C*(h*x+x^2)) (rest : outside ≤ U) :
    (4-h*C)*x - C*x^2 ≤ U := by
  nlinarith

theorem cap (h C : ℝ) (hpos : 0 < h) (hc : 0 ≤ C) (b : Bands h C 0) :
    4/h ≤ C := by
  by_contra! he
  have pos : 0 < 4-h*C := by
    have := (lt_div_iff₀ hpos).mp he
    nlinarith
  let x := min (h/2) ((4-h*C)/(C+1))
  have hx : 0 < x := lt_min (by linarith) (div_pos pos (by linarith))
  have hl : x ≤ h/2 := min_le_left _ _
  have hu : x ≤ (4-h*C)/(C+1) := min_le_right _ _
  have hu' := (le_div_iff₀ (show (0:ℝ) < C+1 by linarith)).mp hu
  have t := b x hx (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hu' hx.le, sq_pos_of_pos hx]

theorem band_loss {h C U : ℝ} (hc : 0 < C) (lo : 2 ≤ h*C)
    (hi : h*C < 4) (b : Bands h C U) : (4-h*C)^2/(4*C) ≤ U := by
  have hp : 0 < 2*C := by linarith
  have ht : 0 < (4-h*C)/(2*C) := div_pos (by linarith) hp
  have hx : (4-h*C)/(2*C) ≤ h/2 := by
    rw [div_le_iff₀ hp]
    nlinarith
  have key := b _ ht (by linarith)
  calc
    _ = (4-h*C)*((4-h*C)/(2*C)) - C*((4-h*C)/(2*C))^2 := by
      field_simp
      ring
    _ ≤ U := key

theorem curve_loss {h U : ℝ} (hl : 63504 < 1000000*h)
    (hu : 1000000*h < 63505) (b : Bands h 62 U) : 1/64000 < U := by
  have f := band_loss (C:=62) (by norm_num) (by linarith) (by linarith) b
  have hq : (6269:ℝ)/100000 < 4-h*62 := by linarith
  have hmul : ((6269:ℝ)/100000)^2 < (4-h*62)^2 :=
    pow_lt_pow_left₀ hq (by norm_num) (by norm_num)
  linarith

theorem density_bound {h C : ℝ} (lo : 63504 < 1000000*h)
    (hi : 1000000*h < 63505) (hc : 0 ≤ C) (b : Bands h C 0) :
    6298/100 < C := by
  have hp : 0 < h := by linarith
  apply lt_of_lt_of_le _ (cap _ _ hp hc b)
  rw [lt_div_iff₀ hp]
  linarith

theorem curves_count {h : ℝ} (lo : 63504 < 1000000*h)
    (hi : 1000000*h < 63505) {k : ℕ} (b : Bands h k 0) : 63 ≤ k := by
  have := density_bound lo hi (by positivity) b
  have key : (62:ℝ) < k := by linarith
  exact_mod_cast key

theorem disjoint_upper {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (b : Bands h (1/t) 0) : t ≤ h/4 := by
  have hc := cap _ _ hh (by positivity) b
  rw [div_le_div_iff₀ hh ht] at hc
  linarith

end GridDensity
