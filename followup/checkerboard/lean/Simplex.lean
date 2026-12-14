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

theorem tri_eq :
    ((n:ℝ)+1)*(a-b) * tri n a b c =
      area (n+1) a a c - area (n+1) a b c := by
  have cont (u : ℝ) : Continuous (slice (n+1) a u c) :=
    slice_cont _ continuous_const continuous_const continuous_const continuous_id
  unfold tri area
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    ((cont a).intervalIntegrable _ _) ((cont b).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  exact fun s _ => marked_eq n a b c s

theorem triangle_power :
    ((n:ℝ)+3)*(n+2)*(n+1) * tri n a b c = H₄ a a b c n := by
  have ca : Continuous (fun b => ((n:ℝ)+3)*(n+2)*(n+1)*tri n a b c) := by
    apply continuous_const.mul
    unfold tri
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    exact marked_cont _ continuous_const continuous_fst continuous_const continuous_snd
  suffices h : (fun b => ((n:ℝ)+3)*(n+2)*(n+1)*tri n a b c) = fun b => H₄ a a b c n from congrFun h b
  apply Continuous.ext_on (dense_compl_singleton a) ca (h4cont n a c)
  intro y hy
  have ne : a-y ≠ 0 := sub_ne_zero.mpr (Ne.symm (show y ≠ a from hy))
  apply mul_left_cancel₀ ne
  dsimp
  have h := (powerDD (n+3)).kdiff' a y c
  rw [hk,hh (n+1),hh (n+1)] at h
  rw [h,←area_power,←area_power,Nat.cast_succ]
  linear_combination ((n:ℝ)+3)*(n+2)*tri_eq n a y c

/-- The first barycentric coordinate is x. Its weight 6x includes
the normalization for the reference simplex of area 1/2. -/
theorem simplex_formula :
    (∫ s in (0:ℝ)..1, ∫ x in (0:ℝ)..s, 6*x*((line a b c s x)/90)^n) =
    H₄ a a b c n / (ways n * 90^n) := by
  have inner (s : ℝ) :
      (∫ x in (0:ℝ)..s, 6*x*((line a b c s x)/90)^n) =
      (6/90^n)*marked n a b c s := by
    unfold marked
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [div_pow]
    ring
  simp only [inner,intervalIntegral.integral_const_mul]
  rw [←triangle_power]
  change 6/90^n * tri n a b c = _
  unfold ways
  field_simp
  ring

end
end Board
