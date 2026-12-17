import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace Reveal
namespace Diamond

/-! The scalar line bound used in both geometric tests. -/

def clip (a v : ℝ) : ℝ := if a^2 ≤ 3*v^2 then 1 else 3*v^2 / a^2

variable {a v t : ℝ}

theorem clip_range (a v : ℝ) : 0 ≤ clip a v ∧ clip a v ≤ 1 := by
  unfold clip
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    have h₀ : 0 < a^2 := lt_of_le_of_lt (by positivity) (lt_of_not_ge h)
    exact ⟨by positivity,(div_le_one h₀).mpr (lt_of_not_ge h).le⟩

theorem clip_square (a v : ℝ) : clip a v * a^2 ≤ 3*v^2 := by
  unfold clip
  split
  · simpa only [one_mul]
  next h =>
    have h₀ : 0 < a^2 := lt_of_le_of_lt (by positivity) (lt_of_not_ge h)
    rw [div_mul_cancel₀ _ h₀.ne']

theorem clip_linear (ha : 0 ≤ a) (hv : 0 ≤ v) : clip a v * a ≤ 2*v := by
  by_cases h : a ≤ 2*v
  · exact (mul_le_of_le_one_left ha (clip_range a v).2).trans h
  have h₁ := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ 2*v by positivity)
  have h₂ := clip_square a v
  have h₃ : 0 < a := by linarith
  apply le_of_mul_le_mul_right _ h₃
  nlinarith

theorem clip_cube (ha : 0 ≤ a) (hv : 0 ≤ v) :
    3*v^2*a - 2*v^3 ≤ clip a v * a^3 := by
  unfold clip
  split
  · linarith only [mul_nonneg (show 0 ≤ a+2*v by positivity) (sq_nonneg (a-v))]
  next h =>
    have h₀ : 0 < a^2 := lt_of_le_of_lt (by positivity) (lt_of_not_ge h)
    rw [show a^3 = a^2*a by ring,← mul_assoc,div_mul_cancel₀ _ h₀.ne']
    exact sub_le_self _ (by positivity)

theorem clip_tangent (ha : 0 ≤ a) (hv : 0 ≤ v) (ht : 0 ≤ t)
    {d : ℝ} (hd : a^3 - 3*t*a^2 ≤ d) :
    3*v^2*a - 2*v^3 - 9*t*v^2 ≤ clip a v * d := by
  have h₁ := clip_cube ha hv
  have h₂ := mul_le_mul_of_nonneg_left (clip_square a v) (show 0 ≤ 3*t by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hd (clip_range a v).1
  linarith

theorem missing_direction {x q g b L : ℝ} (hx : 0 ≤ x) (hq : q ≤ b)
    (h : 3*b ≤ g+L) :
    3*x*q - x*(g+L) ≤ 0 := by
  have h₁ : 3*q ≤ g+L := by linarith
  linarith [mul_le_mul_of_nonneg_left h₁ hx]

theorem optimal_scale {u g : ℝ} (hg : 0 < g) :
    3*(u/(2*g))^2*48*u - 2*(u/(2*g))^3*96*g = 12*u^3/g^2 := by
  field_simp
  ring

end Diamond
end Reveal
