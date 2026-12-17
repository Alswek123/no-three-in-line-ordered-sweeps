import WinParity

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Local inequalities in the signed pair estimate. -/
variable {I : Type*}

theorem line_square (S : Finset I) (f : I → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, f i * f j) - ∑ i ∈ S, (f i)^2 =
        (∑ i ∈ S, f i)^2 - ∑ i ∈ S, (f i)^2 := by
  rw [pow_two, sum_mul]
  simp only [mul_sum]

theorem signed_pairs [DecidableEq I] (S : Finset I) (f : I → ℝ) {M : ℝ}
    (h : ∀ i ∈ S, |f i| ≤ M) :
    -(M * ∑ i ∈ S, |f i|) ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, f i * f j := by
  have h1 : ∑ i ∈ S, f i ^ 2 ≤ M * ∑ i ∈ S, |f i| := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)
  have h2 : (∑ i ∈ S, f i ^ 2) + (∑ i ∈ S, ∑ j ∈ S.erase i, f i*f j) =
      (∑ i ∈ S, f i)^2 := by
    rw [← sum_add_distrib, pow_two,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [pow_two,mul_sum]
    exact add_sum_erase S (fun j => f i*f j) hi
  linarith [sq_nonneg (∑ i ∈ S, f i)]

theorem pair_bound (x y z p q r : ℝ)
    (hi : 0 ≤ x-p-q) (hj : 0 ≤ y-p-r) (hk : 0 ≤ z-q-r) :
    p+q+r ≤ (x+y+z)/2 := by linarith

theorem covariance_bound (x y z p q r e : ℝ)
    (hx : 1/2+e ≤ x) (hy : 1/2+e ≤ y) (hz : 1/2+e ≤ z) (he : 0 ≤ e)
    (hi : 0 ≤ x-p-q) (hj : 0 ≤ y-p-r) (hk : 0 ≤ z-q-r) :
    (p-x*y)+(q-x*z)+(r-y*z) ≤ -3*e/2 := by
  have ax : 0 ≤ x-1/2 := by linarith
  have ay : 0 ≤ y-1/2 := by linarith
  have az : 0 ≤ z-1/2 := by linarith
  linarith [mul_nonneg ax ay, mul_nonneg ax az, mul_nonneg ay az]

theorem dense_count {e v b : ℕ} (hb : b + v = 2*e + 1)
    (h : 2501 * v ≤ 4502 * e) : 500*e ≤ 2501*b := by omega

theorem deletion_density {e v : ℕ} (he : 30000 < e) (h : 5*v ≤ 9*e) :
    2501*v < 4502*(e-1) := by omega

theorem log_margin : (5002 : ℚ) / 1000 + 995 / 1000 < 6 := by norm_num

theorem fractional_cut : (2:ℚ)^21 < (4288/1000)^10 ∧
    4288 / (1000:ℚ) - 1 - 299/100 * (21/10 - 1) = -1/1000 := by
  constructor <;> norm_num

end Bundles
end Reveal
