import ArcIntegral

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open MeasureTheory
noncomputable section

theorem one_sided (x : ℝ) {a b : ℝ} (ab : a ≤ b) :
    f (x-b) ≤ f (x-a) + 2*(b-a) := by
  have p : 2*(x-b)-1 ≤ 2*(x-a)-1 := by linarith
  have h : ∀ z y : ℝ, z ≤ y → z^3 ≤ y^3 := by
    intro z y le
    have non : 0 ≤ z^2 + z*y + y^2 := by
      nlinarith [sq_nonneg (y+z),sq_nonneg z,sq_nonneg y]
    nlinarith only [mul_nonneg (sub_nonneg.mpr le) non]
  unfold f
  linarith only [h _ _ p]

theorem shifted_range {x t : ℝ} (lo : 0 ≤ t) (hi : t ≤ x) (cap : x ≤ 1) :
    0 ≤ f (x-t) ∧ f (x-t) ≤ 2 := by
  obtain ⟨a,b⟩ := f_range (x:=x-t) (by linarith) (by linarith)
  constructor <;> linarith

theorem average_range {x t : ℝ} (lo : 0 ≤ t) (hi : t ≤ x) (cap : x ≤ 1) :
    0 ≤ G x t ∧ G x t ≤ 2 := by
  rw [←inner]
  have h : ∀ r ∈ Set.Icc (0:ℝ) 1, 0 ≤ f (x-r*t) ∧ f (x-r*t) ≤ 2 := by
    intro r hr
    apply shifted_range (mul_nonneg hr.1 lo) _ cap
    exact (mul_le_of_le_one_left lo hr.2).trans hi
  have u : Continuous fun r : ℝ => f (x-r*t) := by unfold f; fun_prop
  have v : Continuous fun _ : ℝ => (2:ℝ) := continuous_const
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun r hr => (h r hr).1),?_⟩
  have q := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (u.intervalIntegrable _ _) (v.intervalIntegrable _ _) (fun r hr => (h r hr).2)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using q

theorem average_one_sided (x : ℝ) {a b : ℝ} (ab : a ≤ b) :
    G x b ≤ G x a + 2*(b-a) := by
  have u (t : ℝ) : Continuous fun r : ℝ => f (x-r*t) := by unfold f; fun_prop
  have v : Continuous fun _ : ℝ => 2*(b-a) := continuous_const
  have q := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ) ≤ 1 by norm_num)
    ((u b).intervalIntegrable _ _) (((u a).add v).intervalIntegrable _ _) (by
      intro r hr
      have a' := one_sided x (mul_le_mul_of_nonneg_left ab hr.1)
      have b' := mul_le_of_le_one_left (sub_nonneg.mpr ab) hr.2
      change f (x-r*b) ≤ f (x-r*a) + 2*(b-a)
      linarith)
  change (∫ r in (0:ℝ)..1, f (x-r*b)) ≤ (∫ r in (0:ℝ)..1, f (x-r*a) + 2*(b-a)) at q
  rw [intervalIntegral.integral_add ((u a).intervalIntegrable _ _) (v.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,one_smul,inner,inner] at q
  exact q

theorem kernel_one_sided {x a b : ℝ} (lo : 0 ≤ a) (ab : a ≤ b)
    (hi : b ≤ x) (cap : x ≤ 1) :
    f (x-b)*G x b ≤ f (x-a)*G x a + 8*(b-a) := by
  have u := shifted_range lo (ab.trans hi) cap
  have v := average_range (lo.trans ab) hi cap
  have w := sub_nonneg.mpr ab
  have p := mul_le_mul_of_nonneg_right (one_sided x ab) v.1
  have q := mul_le_mul_of_nonneg_left (average_one_sided x ab) u.1
  linarith only [p,q,mul_le_mul_of_nonneg_right v.2 w,mul_le_mul_of_nonneg_right u.2 w]

end
end ArcColour
