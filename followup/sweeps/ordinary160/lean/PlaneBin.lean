import PlaneHinge

noncomputable section
open Finset
open scoped Classical Real
namespace PlaneSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

def theta (j z : ℝ) := z*(j+1)/(j+z)
def chord (a b j z : ℝ) := lerp (theta j z) a b
def inc (a b j : ℝ) := 2*b*part (b-a)/j
def quad (a b j z : ℝ) := (lerp z a b)^2 + inc a b j * (z-z^2)
def score (a b j : ℝ) := (a^2+a*b+b^2)/3 + part (b-a)*b/(3*j)

variable {a b j z : ℝ}
theorem theta_gap (hj : 0 < j) (hz : 0 ≤ z) :
    theta j z - z = z*(1-z)/(j+z) := by
  unfold theta
  field_simp
  ring

theorem restore (hj : 0 < j) (hz : 0 ≤ z) (a b : ℝ) :
    lerp z (j*a) ((j+1)*b) / (j+z) = chord a b j z := by
  unfold chord lerp theta
  field_simp
  ring

theorem theta_bounds (hj : 0 < j) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    z ≤ theta j z ∧ theta j z ≤ 1 ∧ theta j z - z ≤ z*(1-z)/j := by
  have s := mul_nonneg hz (sub_nonneg.mpr hz1)
  constructor
  · rw [← sub_nonneg,theta_gap hj hz]
    exact div_nonneg s (by positivity)
  constructor
  · unfold theta
    rw [div_le_iff₀ (by positivity : 0 < j+z)]
    linarith [mul_nonneg hj.le (sub_nonneg.mpr hz1)]
  rw [theta_gap hj hz]
  exact div_le_div_of_nonneg_left s hj (le_add_of_nonneg_right hz)

theorem bin_upper (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 < j) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (chord a b j z)^2 ≤ quad a b j z := by
  obtain ⟨m,k,r⟩ := theta_bounds hj hz hz1
  have cn : 0 ≤ chord a b j z :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr k) ha) (mul_nonneg (hz.trans m) hb)
  have e : chord a b j z - lerp z a b = (b-a)*(theta j z-z) := by
    unfold chord lerp
    ring
  unfold quad inc part
  rcases le_total b a with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,zero_div,zero_mul,add_zero]
    have d := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr m)
    exact pow_le_pow_left₀ cn (by linarith) 2
  rw [max_eq_right (sub_nonneg.mpr h)]
  have low : lerp z a b ≤ chord a b j z := by
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr m)]
  have hi : chord a b j z ≤ b := by
    unfold chord lerp
    linarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h)]
  have q := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr h)
  have u := mul_le_mul (show chord a b j z-lerp z a b ≤ (b-a)*(z*(1-z)/j) from e.trans_le q)
    (show chord a b j z+lerp z a b ≤ 2*b by linarith)
    (show 0 ≤ chord a b j z+lerp z a b from add_nonneg cn
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hz1) ha) (mul_nonneg hz hb)))
    (by
      have := sub_nonneg.mpr h
      have := sub_nonneg.mpr hz1
      positivity)
  have g : 2*b*(b-a)/j*(z-z^2) = (b-a)*(z*(1-z)/j)*(2*b) := by ring
  rw [g]
  linarith

open MeasureTheory

theorem quad_eq (a b j : ℝ) :
    quad a b j = fun z => a^2 + (2*a*(b-a)+inc a b j)*z + ((b-a)^2-inc a b j)*z^2 := by
  funext z
  unfold quad lerp
  ring

lemma quad_cont (a b j : ℝ) : Continuous (quad a b j) := by
  rw [quad_eq]
  fun_prop

theorem quad_integral (a b j : ℝ) : (∫ z in (0:ℝ)..1, quad a b j z) = score a b j := by
  rw [quad_eq]
  have k (c : ℝ) : IntervalIntegrable (fun z : ℝ => a^2 + c*z) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have l (c : ℝ) : IntervalIntegrable (fun z : ℝ => c*z^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (k _) (l _),
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,integral_pow]
  unfold inc score
  simp only [smul_eq_mul]
  norm_num
  ring

theorem bin_integral {f : ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 < j)
    (hi : IntervalIntegrable (fun z => (f z)^2) volume 0 1)
    (h : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ f z ∧ (j+z)*f z ≤ lerp z (j*a) ((j+1)*b)) :
    (∫ z in (0:ℝ)..1, (f z)^2) ≤ score a b j := by
  rw [← quad_integral]
  refine intervalIntegral.integral_mono_on zero_le_one hi
    ((quad_cont _ _ _).intervalIntegrable _ _) ?_
  intro z hz
  obtain ⟨lo,hi⟩ := h z hz
  have e : f z ≤ chord a b j z := by
    rw [← restore hj hz.1, le_div_iff₀ (add_pos_of_pos_of_nonneg hj hz.1),mul_comm]
    exact hi
  exact (pow_le_pow_left₀ lo e 2).trans (bin_upper ha hb hj hz.1 hz.2)

end PlaneSweep
