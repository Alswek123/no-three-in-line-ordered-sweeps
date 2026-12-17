import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

noncomputable section
open Finset
open scoped Classical Real
namespace PlaneSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

/-- The exact integer acceptance test. Exhaustive evaluation of this
    predicate on the generated scores is external to this file. -/
def stage (n v : ℕ) : Prop :=
  303964 * v < n * 10^18

def peak : ℝ := 1000000 / 303964
def maxLine : ℝ := 31984683 / 16000000
def gamma : ℝ := 25097652704 / 25097634175
def coeff : ℝ := 1568603294 / 1000000000
def delta : ℝ := 1 / 100000000000

theorem angular_peak {n v : ℕ} (h : stage n v) : (v:ℝ)/(n*10^12) ≤ peak := by
  unfold stage at h
  have hn : 0 < n := by
    by_contra! hh
    have hz : n = 0 := Nat.eq_zero_of_le_zero hh
    simp [hz] at h
  have h' : 303964 * (v:ℝ) < (n:ℝ) * 10^18 := by exact_mod_cast h
  unfold peak
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem scale_mass :
    gamma * 4015621468 / (160^2*10^5) = coeff ∧
    1568603 / 1000000 < coeff := by
  norm_num [gamma, coeff]

theorem margin : 0 < delta ∧ delta < 1/4 := by norm_num [delta]

theorem line_margin {l : ℝ} (hl : l ≤ maxLine) :
    gamma*l ≤ 2-3*delta := by
  have g : 0 < gamma := by norm_num [gamma]
  exact (mul_le_mul_of_nonneg_left hl g.le).trans (by norm_num [gamma,maxLine,delta])

theorem pi_margin : (3.14159265358:ℝ) < π :=
  lt_trans (by norm_num) Real.pi_gt_d20

theorem pair_margin {r : ℝ} (h : r ≤ peak) :
    (gamma^2)*(3/π^2)*r ≤ 1-3*delta := by
  have lo : 0 < (3.14159265358:ℝ) := by norm_num
  have k : 3 / π^2 ≤ (3:ℝ)/3.14159265358^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ lo.le pi_margin.le 2)
  have t : 0 ≤ peak := by norm_num [peak]
  have g : 0 ≤ gamma^2 := by positivity
  calc
    _ ≤ gamma^2 * (3/π^2)*peak :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ gamma^2 * (3/3.14159265358^2)*peak :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k g) t
    _ ≤ _ := by norm_num [gamma,peak,delta]

/-- The line error and the logarithmic pair error can both be absorbed. -/
theorem sweep_slack {n v : ℕ} {L T l r logn : ℝ} (hs : stage n v)
    (hn : 0 ≤ logn) (hl : l ≤ maxLine) (hr : r ≤ v/(n*10^12))
    (hL : L ≤ gamma*l+delta)
    (hT : T ≤ gamma^2*(3/π^2)*r*logn+delta*logn) :
    L ≤ 2-delta ∧ T ≤ (1-2*delta)*logn := by
  constructor
  · linarith [line_margin hl,margin.1]
  linarith [mul_le_mul_of_nonneg_right (pair_margin (hr.trans (angular_peak hs))) hn]

end PlaneSweep
