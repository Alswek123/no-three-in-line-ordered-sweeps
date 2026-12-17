import PlaneHinge

noncomputable section
open Finset
open scoped Classical Real
namespace PlaneSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

def arc (u a b t : ℝ) := u*t/(a+b*t)
def tangent (u a b m t : ℝ) := u*(a*t+b*m^2)/(a+b*m)^2

theorem tangent_gap {u a b m t : ℝ} (ht : 0 < a+b*t) (hm : 0 < a+b*m) :
    tangent u a b m t - arc u a b t =
      u*a*b*(t-m)^2/((a+b*m)^2*(a+b*t)) := by
  unfold tangent arc
  field_simp
  ring

theorem tangent_upper {u a b m t : ℝ} (ht : 0 < a+b*t) (hm : 0 < a+b*m)
    (s : 0 ≤ u*a*b) : arc u a b t ≤ tangent u a b m t := by
  rw [← sub_nonneg,tangent_gap ht hm]
  exact div_nonneg (mul_nonneg s (sq_nonneg _)) (by positivity)

theorem tangent_ends (u a b j t : ℝ) :
    tangent u a b (j+1/2) t = u*(4*a*t+b*(2*j+1)^2)/(2*a+b*(2*j+1))^2 := by
  have e : 2*a+b*(2*j+1) = 2*(a+b*(j+1/2)) := by ring
  rw [e,mul_pow]
  unfold tangent
  have k : u*(4*a*t+b*(2*j+1)^2) = 2^2*(u*(a*t+b*(j+1/2)^2)) := by ring
  rw [k,mul_div_mul_left _ _ (by norm_num : (2:ℝ)^2 ≠ 0)]

theorem secant_gap {u a b j z : ℝ} (hl : 0 < a+b*j) (hr : 0 < a+b*(j+1))
    (hs : 0 < a+b*(j+z)) :
    lerp z (arc u a b j) (arc u a b (j+1)) - arc u a b (j+z) =
      -(u*a*b)*z*(1-z) / ((a+b*j)*(a+b*(j+1))*(a+b*(j+z))) := by
  unfold lerp arc
  field_simp
  ring

theorem secant_upper {u a b j z : ℝ} (hl : 0 < a+b*j) (hr : 0 < a+b*(j+1))
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s : u*a*b ≤ 0) :
    arc u a b (j+z) ≤ lerp z (arc u a b j) (arc u a b (j+1)) := by
  have hm : 0 < a+b*(j+z) := by
    by_cases bz : 0 ≤ b
    · linarith [mul_nonneg bz z0]
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge bz) (sub_nonneg.mpr z1)]
  rw [← sub_nonneg,secant_gap hl hr hm]
  exact div_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr s) z0)
    (sub_nonneg.mpr z1)) (by positivity)

theorem arc_bound {u a b j z : ℝ} (hl : 0 < a+b*j) (hr : 0 < a+b*(j+1))
    (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    let f := if 0 < u*a*b then tangent u a b (j+1/2) else arc u a b
    arc u a b (j+z) ≤ lerp z (f j) (f (j+1)) := by
  dsimp only
  split
  · rename_i s
    have hm : 0 < a+b*(j+z) := by
      by_cases bz : 0 ≤ b
      · linarith [mul_nonneg bz z0]
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge bz) (sub_nonneg.mpr z1)]
    have hc : 0 < a+b*(j+1/2) := by linarith
    refine (tangent_upper hm hc s.le).trans_eq ?_
    unfold lerp tangent
    ring
  exact secant_upper hl hr z0 z1 (le_of_not_gt (by assumption))

theorem rect_length {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    part (min b d - max a c) =
      part (b-c) - part (b-d) - part (a-c) + part (a-d) := by
  simp only [part,max_def,min_def]
  split_ifs <;> linarith

theorem empty_cut {u v r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : u*s+v*r ≤ 0) :
    part (u/r+v/s) = 0 := by
  apply max_eq_left
  rw [div_add_div _ _ hr.ne' hs.ne',div_nonpos_iff]
  exact Or.inr ⟨by linarith, (mul_pos hr hs).le⟩

end PlaneSweep
