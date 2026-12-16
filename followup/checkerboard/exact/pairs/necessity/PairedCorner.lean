import PairedWidth

/-! Sharpness of the dual tail inequality and equality at the width threshold. -/
open MeasureTheory
namespace Paired
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
  {a b c d : ℝ}

theorem sharp (hx : Uniform μ X) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    Uniform μ (fun z => 1-X z) ∧
    (∫ z, put (2*r-1) (X z+(1-X z)) + put (2*r-1) (X z-(1-X z)) ∂μ) = r^2 := by
  refine ⟨hx.reflect,?_⟩
  have h (x : ℝ) : put (2*r-1) (x+(1-x)) + put (2*r-1) (x-(1-x)) = 2*put r x := by
    unfold put
    rw [max_eq_right (show 2*r-1-(x+(1-x)) ≤ 0 by linarith),zero_add]
    rcases le_total r x with k|k
    · rw [max_eq_right (show 2*r-1-(x-(1-x)) ≤ 0 by linarith),
          max_eq_right (show r-x ≤ 0 by linarith),mul_zero]
    · rw [max_eq_left (show 0 ≤ 2*r-1-(x-(1-x)) by linarith),
          max_eq_left (show 0 ≤ r-x by linarith)]
      ring
  simp_rw [h]
  rw [integral_const_mul,(hx.test _ (put_cont r)).2,put_integral ⟨hr,by linarith⟩]
  ring

theorem strict_gap {u v : ℝ} (hu : 0 < u) (hv : v < 0) :
    max (u+v) 0 < max u 0 + max v 0 := by
  rw [max_eq_left hu.le,max_eq_right hv.le,add_zero]
  exact max_lt (by linarith) hu

theorem tight_point {r x y : ℝ} (hr : r ≤ 1/2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : put (2*r-1) (x+y) + put (2*r-1) (x-y) = put r x + put r (1-y)) :
    0 ≤ (r-x)*(r-(1-y)) := by
  unfold put at h
  rw [max_eq_right (show 2*r-1-(x+y) ≤ 0 by linarith),zero_add,
    show 2*r-1-(x-y) = (r-x)+(r-(1-y)) by ring] at h
  rcases le_total 0 (r-x) with h₁|h₁
  · rcases le_total 0 (r-(1-y)) with h₂|h₂
    · exact mul_nonneg h₁ h₂
    rcases eq_or_lt_of_le h₁ with e|e
    · rw [← e,zero_mul]
    rcases eq_or_lt_of_le h₂ with f|f
    · rw [f,mul_zero]
    exact False.elim ((strict_gap e f).ne h)
  · rcases le_total (r-(1-y)) 0 with h₂|h₂
    · exact mul_nonneg_of_nonpos_of_nonpos h₁ h₂
    rcases eq_or_lt_of_le h₁ with e|e
    · rw [e,zero_mul]
    rcases eq_or_lt_of_le h₂ with f|f
    · rw [← f,mul_zero]
    rw [add_comm (r-x),add_comm (max (r-x) 0)] at h
    exact False.elim ((strict_gap f e).ne h)

theorem tight_tail (hx : Uniform μ X) (hy : Uniform μ Y) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hi : Integrable (fun z =>
      put (2*r-1) (X z+Y z) + put (2*r-1) (X z-Y z)) μ)
    (he : r^2 ≤ ∫ z, put (2*r-1) (X z+Y z) + put (2*r-1) (X z-Y z) ∂μ) :
    ∀ᵐ z ∂μ, 0 ≤ (r-X z)*(r-(1-Y z)) := by
  obtain ⟨ix,ex⟩ := hx.test _ (put_cont r)
  obtain ⟨iy,ey⟩ := hy.reflect.test _ (put_cont r)
  have hi' := (ix.add iy).sub hi
  have lo := lower_tail hx hy hr hr' hi
  have z := integral_eq_zero_iff_of_nonneg_ae (μ:=μ) (by
    filter_upwards [hx.range,hy.range] with z a b
    exact sub_nonneg.mpr (put_point hr' a.1 b.1)) hi'
  have hi₀ := z.mp (by
    simp only [Pi.sub_apply]
    rw [integral_sub (ix.add iy) hi]
    simp only [Pi.add_apply]
    rw [integral_add ix iy, ex, ey, put_integral ⟨hr,by linarith⟩]
    linarith only [he,lo])
  filter_upwards [hx.range,hy.range,hi₀] with z a b k
  exact tight_point hr' a.1 b.1 (sub_eq_zero.mp k).symm

/-- At the threshold all mass is in two opposite closed rectangles.
The two boundary lines have zero measure under the uniform marginals. -/
theorem corner [IsProbabilityMeasure μ] (h : Law μ X Y a b c d) {t : ℝ}
    (ht : b-a = 2*t) (ht' : t < 8098/100000) (hR : R t = 0) :
    a = t-1 ∧ ∀ᵐ z ∂μ, 0 ≤ (2*t-X z)*(2*t-(1-Y z)) := by
  have hp : 0 < t := by linarith [h.left]
  obtain ⟨h₀,h₁,h₂⟩ := moments h
  have hv := variance ht h₀ h₁ h₂
  have hm : a+t ≤ 1/2 := by
    by_contra! hq
    have f := mul_pos (sub_pos.mpr h.left) (show 0 < a+b-1 by linarith)
    have g := mul_pos (sub_pos.mpr h.right) (show 0 < c+d-1 by linarith [h.gap,h.right])
    linarith only [h₀,h₁,f,g]
  have ha : a = t-1 := by
    have hu : 0 < 3/2-2*t+(1/2-a-t) := by linarith
    have hh : 12*t*(3/2-2*t+(1/2-a-t)) * (a-(t-1)) = 0 := by
      linarith only [hv,hR]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
  refine ⟨ha,?_⟩
  have hc := put_cont (2*(2*t)-1)
  obtain ⟨i,j⟩ := h.both _ hc
  apply tight_tail h.x h.y (by linarith) (by linarith) i
  rw [j]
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
  have hb : b = 3*t-1 := by linarith
  rw [ha,hb] at hj ⊢
  linarith only [hj,hk]

#print axioms Paired.corner
end
end Paired
