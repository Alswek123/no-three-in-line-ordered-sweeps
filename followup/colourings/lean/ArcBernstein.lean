import ArcCubic

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section

lemma half1 (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) :
    J ((0+z)/2) ≤ 481/147 := by
  have a : 0 ≤ 1-z := sub_nonneg.mpr hi
  have h : 481/147 - J ((0+z)/2) = (
      3232320*(1-z)^7 +
      18952080*z^1*(1-z)^6 +
      44643060*z^2*(1-z)^5 +
      54661320*z^3*(1-z)^4 +
      37874445*z^4*(1-z)^3 +
      14968380*z^5*(1-z)^2 +
      3157896*z^6*(1-z)^1 +
      279048*z^7)/987840 := by
    unfold J
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

lemma half2 (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) :
    J ((1+z)/2) ≤ 481/147 := by
  have a : 0 ≤ 1-z := sub_nonneg.mpr hi
  have h : 481/147 - J ((1+z)/2) = (
      279048*(1-z)^7 +
      748776*z^1*(1-z)^6 +
      513660*z^2*(1-z)^5 +
      469035*z^3*(1-z)^4 +
      1404480*z^4*(1-z)^3 +
      1433796*z^5*(1-z)^2 +
      501312*z^6*(1-z)^1)/987840 := by
    unfold J
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem upper_J {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) : J x ≤ 481/147 := by
  by_cases h : x ≤ 1/2
  · have a := half1 (2*x) (by linarith) (by linarith)
    rwa [show (0+2*x)/2 = x by ring] at a
  · have a := half2 (2*x-1) (by linarith) (by linarith)
    rwa [show (1+(2*x-1))/2 = x by ring] at a

theorem risk_margin {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    (2001/2000:ℝ)^2 * (J x/2) * (61/100) < 999/1000 := by
  linarith only [upper_J lo hi]

theorem saving : (1400/2001 : ℝ) < 7/10 := by norm_num

end
end ArcColour
