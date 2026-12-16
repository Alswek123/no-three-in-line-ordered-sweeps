import PairedLaw

/-! A family of dual tests for the whole lower tail. -/
open MeasureTheory
namespace Paired
noncomputable section

def put (r x : ℝ) := max (r-x) 0
theorem put_cont (r : ℝ) : Continuous (put r) := by unfold put; fun_prop

theorem put_integral {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..1, put r x) = r^2/2 := by
  have h := put_cont r
  have a : (∫ x in (0:ℝ)..r, put r x) = ∫ x in (0:ℝ)..r, r-x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hr.1]
    intro x hx
    exact max_eq_left (sub_nonneg.mpr hx.2)
  have b : (∫ x in r..1, put r x) = ∫ _x in r..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hr.2]
    intro x hx
    exact max_eq_right (sub_nonpos.mpr hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 r)
    (h.intervalIntegrable r 1),a,b,
    intervalIntegral.integral_sub (g:=fun x : ℝ => x) (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

theorem put_point {r x y : ℝ} (hr : r ≤ 1/2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    put (2*r-1) (x+y) + put (2*r-1) (x-y) ≤ put r x + put r (1-y) := by
  unfold put
  rw [max_eq_right (show 2*r-1-(x+y) ≤ 0 by linarith),zero_add]
  exact max_le (by linarith [le_max_left (r-x) 0,le_max_left (r-(1-y)) 0])
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
  {a b c d : ℝ}

/-- This inequality only uses the two uniform marginals. -/
theorem lower_tail (hx : Uniform μ X) (hy : Uniform μ Y) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hi : Integrable (fun z =>
      put (2*r-1) (X z+Y z) + put (2*r-1) (X z-Y z)) μ) :
    (∫ z, put (2*r-1) (X z+Y z) + put (2*r-1) (X z-Y z) ∂μ) ≤ r^2 := by
  obtain ⟨ix,ex⟩ := hx.test _ (put_cont r)
  obtain ⟨iy,ey⟩ := hy.reflect.test _ (put_cont r)
  have h := integral_mono_ae hi (ix.add iy) (by
    filter_upwards [hx.range,hy.range] with z a b
    exact put_point hr' a.1 b.1)
  simp only [Pi.add_apply] at h
  rw [integral_add ix iy, ex, ey, put_integral ⟨hr,by linarith⟩] at h
  linarith only [h]

theorem left_obstruction (h : Law μ X Y a b c d) {t : ℝ} (ht : b-a = 2*t)
    (ht' : t ≤ 1/4) : t-1 ≤ a := by
  have hp : 0 < t := by linarith [h.left]
  have hc := put_cont (2*(2*t)-1)
  obtain ⟨i,j⟩ := h.both _ hc
  have hi := lower_tail h.x h.y (by linarith) (by linarith) i
  rw [j] at hi
  have hj : (∫ x in a..b, (2*(2*t)-1)-x) ≤ ∫ x in a..b, put (2*(2*t)-1) x := by
    apply intervalIntegral.integral_mono_on h.left.le
      ((show Continuous (fun x => (2*(2*t)-1)-x) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro x _
    exact le_max_left _ _
  have hk : 0 ≤ ∫ x in c..d, put (2*(2*t)-1) x :=
    intervalIntegral.integral_nonneg h.right.le (fun _ _ => le_max_right _ _)
  rw [intervalIntegral.integral_sub (g:=fun x : ℝ => x) (continuous_const.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,integral_id] at hj
  have he : b = a+2*t := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [he] at hi hj
  linarith only [hi,hj,hk]

end
end Paired
