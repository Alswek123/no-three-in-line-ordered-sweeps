import MomSize

/-! All coefficients of the off-line moment budget are at most cubic
in the determinant threshold. We keep the majorant symbolic. -/
namespace Heil.Mom
noncomputable section
set_option maxHeartbeats 1500000
variable {B C : ℕ} {t : ℝ}

lemma vCap_growth (ht : 1 ≤ t) (hB : (B:ℝ) ≤ C * t) (H K : ℕ) :
    Risk.vCap B H K ≤ Risk.vCap C H K * t := by
  unfold Risk.vCap
  linarith only [hB, ht, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) K)]

lemma common_growth (ht : 1 ≤ t) (hB : (B:ℝ) ≤ C * t) :
    commonCoeff B ≤ commonCoeff C * t^3 := by
  have ht' := zero_le_one.trans ht
  have a : 4*(B:ℝ)+1 ≤ (4*(C:ℝ)+1)*t := by linarith only [hB,ht]
  have b : 2*(B:ℝ)+1 ≤ (2*(C:ℝ)+1)*t := by linarith only [hB,ht]
  calc
    _ ≤ ((4*(C:ℝ)+1)*t)*3*((2*(C:ℝ)+1)*t)*3 := by unfold commonCoeff; gcongr
    _ = commonCoeff C * t^2 := by unfold commonCoeff; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide))
      (by unfold commonCoeff; positivity)

lemma dual_growth (ht : 1 ≤ t) (hB : (B:ℝ) ≤ C * t) (H K : ℕ) :
    dualCoeff B H K ≤ dualCoeff C H K * t^3 := by
  let d := ((9+(K:ℝ)*3)^2 + 4*(K*3+24*30:ℝ))
  have hd : 0 ≤ d := by unfold d; positivity
  have h1 := (Risk.vCap_pos B H K).le
  have h2 := (Risk.vCap_pos C H K).le
  have ht' := zero_le_one.trans ht
  have g : d + 2*(K*3)*(2*(B:ℝ))*3 ≤ (d + 2*(K*3)*(2*(C:ℝ))*3)*t := by
    linarith only [le_mul_of_one_le_right hd ht,
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α:=ℝ) K)]
  calc
    _ ≤ (Risk.vCap C H K*t)^2 * ((d+2*(K*3)*(2*(C:ℝ))*3)*t) := by
      unfold dualCoeff
      exact mul_le_mul (pow_le_pow_left₀ h1 (vCap_growth ht hB H K) 2) g
        (by positivity) (sq_nonneg _)
    _ = _ := by unfold dualCoeff d; ring

theorem qCoeff_growth (ht : 1 ≤ t) (hB : (B:ℝ) ≤ C * t) (H K : ℕ) :
    qCoeff B H K ≤ qCoeff C H K * t^3 := by
  have h1 := (Risk.vCap_pos B H K).le
  have h2 := (Risk.vCap_pos C H K).le
  have hv := vCap_growth ht hB H K
  have hu : Risk.vCap B H K ≤ Risk.vCap C H K * t^3 :=
    hv.trans (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ ht (show 1 ≤ (3:ℕ) by decide)) h2)
  have hs : Risk.vCap B H K ^ 2 ≤ Risk.vCap C H K ^ 2 * t^3 := by
    refine (pow_le_pow_left₀ h1 hv 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (sq_nonneg _)
  calc
    _ ≤ (K*3:ℝ)*(Risk.vCap C H K ^ 2*t^3+Risk.vCap C H K*t^3) +
          2*(dualCoeff C H K*t^3+commonCoeff C*t^3*2) := by
      unfold qCoeff
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hs hu) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add (dual_growth ht hB H K)
          (mul_le_mul_of_nonneg_right (common_growth ht hB) (by norm_num))) (by norm_num))
    _ = _ := by unfold qCoeff; ring

end
end Heil.Mom
