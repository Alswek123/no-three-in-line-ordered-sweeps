import WinBand

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Scalar and finite-sum steps for the last convex separation. -/
variable {I : Type*}

theorem scalar_score {b u p v q m k e : ℝ}
    (hv : (b-u)*v = |b-u|)
    (hq : q = (1+k*v)*p) (hm : |m-q| ≤ e*p) :
    (k-e)*p*|b-u| ≤ (b-u)*(m-p) := by
  have h0 : (b-u)*(q-p) = k*p*|b-u| := by rw [hq, ← hv]; ring
  have h1 : |(b-u)*(m-q)| ≤ |b-u| * (e*p) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  linarith [(abs_le.mp h1).1]

theorem restore_score (T : Finset I) (b p v q m : I → ℝ) (u k e : ℝ)
    (hv : ∀ i ∈ T, (b i-u)*v i = |b i-u|)
    (hq : ∀ i ∈ T, q i = (1+k*v i)*p i)
    (hm : ∀ i ∈ T, |m i-q i| ≤ e*p i)
    (hs : ∑ i ∈ T, m i = ∑ i ∈ T, p i) :
    (k-e) * (∑ i ∈ T, p i * |b i-u|) ≤
        ∑ i ∈ T, b i * (m i-p i) := by
  rw [mul_sum]
  apply le_trans (b:=∑ i ∈ T, (b i-u)*(m i-p i))
  · apply sum_le_sum
    intro i hi
    rw [← mul_assoc]
    exact scalar_score (hv i hi) (hq i hi) (hm i hi)
  · simp only [sub_mul, sum_sub_distrib, ← mul_sum, hs]
    simp

theorem exact_mass (T : Finset I) (p v : I → ℝ) (k : ℝ)
    (hs : ∑ i ∈ T, v i*p i = 0) :
    ∑ i ∈ T, (1+k*v i)*p i = ∑ i ∈ T, p i := by
  simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,hs,mul_zero,add_zero]

end Bundles
end Reveal
