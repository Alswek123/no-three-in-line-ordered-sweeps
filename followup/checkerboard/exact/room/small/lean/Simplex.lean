import Slices
open MeasureTheory intervalIntegral
namespace Board
noncomputable section

variable (n : ℕ) (a b c : ℝ)

theorem slice_power :
    ((n:ℝ)+1) * slice n a b 0 1 = H₂ a b n := by
  obtain h|h := eq_or_ne a b
  · subst b
    have hline (x : ℝ) : line a a 0 1 x = a := by unfold line; ring
    rw [← hg,power_g]
    simp [slice,hline]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  have h1 := (powerDD (n+1)).gdiff a b
  rw [power_f,power_f,hg] at h1
  rw [h1]
  simpa [mul_left_comm,mul_comm,mul_assoc] using slice_eq n a b 0 1

theorem area_eq :
    ((n:ℝ)+1)*(a-b) * area n a b c =
      slice (n+1) a c 0 1 - slice (n+1) b c 0 1 := by
  unfold area slice
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; unfold line; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold line; fun_prop)]
  apply intervalIntegral.integral_congr
  intro s _
  simpa [line,slice] using slice_eq n a b c s

theorem area_power :
    ((n:ℝ)+2)*(n+1) * area n a b c = H₃ a b c n := by
  have ca : Continuous (fun b => ((n:ℝ)+2)*(n+1)*area n a b c) := by
    apply continuous_const.mul
    unfold area
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    exact slice_cont _ continuous_const continuous_fst continuous_const continuous_snd
  suffices h : (fun b => ((n:ℝ)+2)*(n+1)*area n a b c) = fun b => H₃ a b c n from congrFun h b
  apply Continuous.ext_on (dense_compl_singleton a) ca (h3cont n a c)
  intro y hy
  have ne : a-y ≠ 0 := sub_ne_zero.mpr (Ne.symm (show y ≠ a from hy))
  apply mul_left_cancel₀ ne
  dsimp
  have h := (powerDD (n+2)).hdiff' a y c
  rw [hh,hg (n+1),hg (n+1)] at h
  rw [h,←slice_power,←slice_power,Nat.cast_succ]
  linear_combination ((n:ℝ)+2) * area_eq n a y c

/-- Density 2 on the reference simplex of area 1/2. -/
theorem simplex_formula :
    (∫ s in (0:ℝ)..1, ∫ x in (0:ℝ)..s, 2*((line a b c s x)/180)^n) =
    H₃ a b c n / (ways n * 180^n) := by
  have inner (s : ℝ) :
      (∫ x in (0:ℝ)..s, 2*((line a b c s x)/180)^n) =
      (2/180^n)*slice n a b c s := by
    unfold slice
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [div_pow]
    ring
  simp only [inner,intervalIntegral.integral_const_mul]
  rw [←area_power]
  change 2/180^n * area n a b c = _
  unfold ways
  field_simp
  ring

end
end Board
