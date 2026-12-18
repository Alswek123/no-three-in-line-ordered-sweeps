import ArcReflection
import ArcCharge

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {n : ℕ}

def coefficient (x : ℝ) : ℝ := (61/100)*(2001/2000)^2*(J x/2)

lemma J_nonneg {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) : 0 ≤ J x/2 := by
  rw [←outer]
  exact intervalIntegral.integral_nonneg lo (fun t ht =>
    mul_nonneg (shifted_range ht.1 ht.2 hi).1 (average_range ht.1 ht.2 hi).1)

theorem exact_coefficient {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ coefficient x ∧ coefficient x < 999/1000 := by
  unfold coefficient
  refine ⟨mul_nonneg (by norm_num) (J_nonneg lo hi),?_⟩
  linarith only [risk_margin lo hi]

lemma gap_precise {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) {n X : ℕ}
    (pn : 0 < n) (xn : X ≤ n) (up : (X:ℝ)/n ≤ x) :
    (2001/2000:ℝ)^2 * gapRisk x n X ≤
      coefficient x * (Real.log n + (1+Real.log 200)) + 13 := by
  rw [gap_to_blocks x pn xn]
  have h := (block_sum hi pn up).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (tot_bound pn) (J_nonneg lo hi)) 12)
  unfold coefficient
  linarith only [h]

theorem forward_precise (v : Site n) :
    risk v ≤ coefficient (point v) * (Real.log n + (1+Real.log 200)) + 21 := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  have s := sum_le_sum (s := Icc 1 v.1.val) fun a ha => sum_le_sum (s := Ico 1 a) fun b hb => term_bound v (a:=a) (b:=b) ha hb
  simp_rw [sum_add_distrib,←mul_sum] at s
  have r := gap_precise (by unfold point; positivity) (point_range v).2 np
    v.1.isLt.le (point_range v).1
  have y := error_sum v
  rw [risk_layers]
  unfold gapRisk triSum at r
  unfold triSum at y ⊢
  linarith only [s,r,y,vertical_bound v]

theorem backward_precise (v : Site n) :
    riskBack v ≤ coefficient (1-point v) * (Real.log n + (1+Real.log 200)) + 21 := by
  rw [risk_reverse,←point_turn]
  exact forward_precise (turn v)

theorem weighted_cost :
    (7/10:ℝ) * (∫ x in (0:ℝ)..1, f x * coefficient x) = charged := by
  have e : (fun x : ℝ => f x * coefficient x) =
      fun x : ℝ => ((61/100)*(2001/2000)^2/2) * (f x*J x) := by
    funext x; unfold coefficient; ring
  rw [e, intervalIntegral.integral_const_mul]
  unfold charged
  ring

end
end ArcColour
