import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

noncomputable section
open Finset
open scoped Classical Real
namespace MonoSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

/-- Endpoints of the supplied finite transcript. They are inputs to this theorem. -/
def stage (n v : ℕ) : Prop :=
  (n = 2048 ∧ v ≤ 6737639973196081) ∨
  (n = 4096 ∧ v ≤ 13475279955762834) ∨
  (n = 8192 ∧ v ≤ 26950559920549541) ∨
  (n = 16384 ∧ v ≤ 53901105602027948) ∨
  (n = 32768 ∧ v ≤ 107734827142509581)

def peak : ℝ := 26950559920549541 / 8192000000000000
def maxLine : ℝ := 5653451 / 4000000
def gamma : ℝ := 73478515264 / 51957118025
def coeff : ℝ := 1148101801 / 1000000000
def delta : ℝ := 1 / 100000000000

theorem angular_peak {n v : ℕ} (h : stage n v) : (v:ℝ)/(n*10^12) ≤ peak := by
  unfold peak
  rcases h with ⟨rfl,m⟩|⟨rfl,m⟩|⟨rfl,m⟩|⟨rfl,m⟩|⟨rfl,m⟩ <;>
    refine (div_le_div_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr m) (by positivity)).trans ?_ <;>
    norm_num

theorem scale_mass :
    gamma * 4156569442 / (2*160^2*10^5) = coeff ∧
    11481018 / 10000000 < coeff := by
  norm_num [gamma, coeff]

theorem margin : 0 < delta ∧ delta < 1/4 := by norm_num [delta]

theorem line_margin {l : ℝ} (hl : l ≤ maxLine) :
    gamma*l ≤ 2-3*delta := by
  have g : 0 < gamma := by norm_num [gamma]
  exact (mul_le_mul_of_nonneg_left hl g.le).trans (by norm_num [gamma,maxLine,delta])

theorem pi_margin : (3.14159265358:ℝ) < π :=
  lt_trans (by norm_num) Real.pi_gt_d20

theorem pair_margin {r : ℝ} (h : r ≤ peak) :
    (gamma^2/2)*(3/π^2)*r ≤ 1-3*delta := by
  have lo : 0 < (3.14159265358:ℝ) := by norm_num
  have k : 3 / π^2 ≤ (3:ℝ)/3.14159265358^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ lo.le pi_margin.le 2)
  have t : 0 ≤ peak := by norm_num [peak]
  have g : 0 ≤ gamma^2 / 2 := by positivity
  calc
    _ ≤ gamma^2/2 * (3/π^2)*peak :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ gamma^2/2 * (3/3.14159265358^2)*peak :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k g) t
    _ ≤ _ := by norm_num [gamma,peak,delta]

/-- The line error and the logarithmic pair error can both be absorbed. -/
theorem sweep_slack {n v : ℕ} {L T l r logn : ℝ} (hs : stage n v)
    (hn : 0 ≤ logn) (hl : l ≤ maxLine) (hr : r ≤ v/(n*10^12))
    (hL : L ≤ gamma*l+delta)
    (hT : T ≤ gamma^2/2*(3/π^2)*r*logn+delta*logn) :
    L ≤ 2-delta ∧ T ≤ (1-2*delta)*logn := by
  constructor
  · linarith [line_margin hl,margin.1]
  linarith [mul_le_mul_of_nonneg_right (pair_margin (hr.trans (angular_peak hs))) hn]

end MonoSweep
