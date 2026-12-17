import SweepEnvelope
import SweepMargin
import SweepStep
import SweepTurn

noncomputable section
open Finset
open scoped Classical Real
namespace MonoSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

open MeasureTheory
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Each line contributes at most half the square of its earlier mass. -/
theorem pair_sum [LinearOrder ι] (w : ι → ℝ) :
    (∑ i, ∑ j, if i < j then w i*w j else 0) ≤ (∑ i, w i)^2/2 := by
  have h (i j : ι) : (if i < j then w i*w j else 0) +
      (if j < i then w j*w i else 0) ≤ w i*w j := by
    rcases lt_trichotomy i j with ij|rfl|ji
    · rw [if_pos ij,if_neg (not_lt.mpr ij.le),add_zero]
    · simp [mul_self_nonneg]
    rw [if_neg (not_lt.mpr ji.le),if_pos ji,zero_add,mul_comm]
  have k := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  simp_rw [sum_add_distrib,← Finset.mul_sum] at k
  rw [← sum_mul, sum_comm (f:=fun i j => if j < i then w j*w i else (0:ℝ))] at k
  rw [sq]
  linarith

/-- Four charts have a common system of barycentric weights. Each index
    of κ is a chart-bin pair. The scores are in real units after division
    by 10^12. No bound is assumed pointwise on the unscaled chord square
    by its bin mean. -/
structure Witness (ι κ : Type) [Fintype ι] [Fintype κ] (n v : ℕ) where
  positive : (0:ℝ) < n
  logged : stage n v
  w : ι → ℝ
  w0 : ∀ i, 0 ≤ w i
  w1 : ∑ i, w i = 1
  g : κ → ℝ → ℝ
  s : κ → ι → ℝ
  integrable : ∀ k, IntervalIntegrable (fun z => g k z ^ 2) volume 0 1
  cover : ∀ k, Certified w (g k) (s k)
  cost : ∀ i, ∑ k, s k i ≤ (v:ℝ)/10^12

variable {n v : ℕ}
def Witness.angular (a : Witness ι κ n v) :=
  (∑ k, ∫ z in (0:ℝ)..1, a.g k z ^ 2) / n

theorem Witness.bound (a : Witness ι κ n v) : a.angular ≤ (v:ℝ)/(n*10^12) := by
  have h := pivot_bound a.w0 a.w1 a.g a.s _ a.integrable a.cover a.cost
  refine (div_le_div_of_nonneg_right h a.positive.le).trans_eq ?_
  ring

/-- Conditional numerical conclusion. The hypotheses include the link
    from a discrete prefix to the angular integral and its error. -/
theorem Witness.slack (a : Witness ι κ n v) {L T l logn : ℝ}
    (hn : 0 ≤ logn) (hl : l ≤ maxLine)
    (hL : L ≤ gamma*l+delta)
    (hT : T ≤ gamma^2/2*(3/π^2)*a.angular*logn+delta*logn) :
    L ≤ 2-delta ∧ T ≤ (1-2*delta)*logn :=
  sweep_slack a.logged hn hl a.bound hL hT

end MonoSweep
