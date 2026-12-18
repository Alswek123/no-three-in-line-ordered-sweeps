import ArcVariation

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open MeasureTheory
noncomputable section

lemma mesh_bound (F : ℝ → ℝ) (c : Continuous F) {L u x : ℝ}
    (hu : 0 < u) (hL : 0 ≤ L)
    (lip : ∀ a b, 0 ≤ a → a ≤ b → b ≤ x → F b ≤ F a + L*(b-a))
    (m : ℕ) (fit : (m:ℝ)*u ≤ x) :
    u * ∑ j ∈ Icc 1 m, F ((j:ℝ)*u) ≤
      (∫ t in (0:ℝ)..(m:ℝ)*u, F t) + (m:ℝ)*u*(L*u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at fit
    have fit' : (m:ℝ)*u ≤ x := by linarith
    have step : (m:ℝ)*u ≤ ((m:ℝ)+1)*u := by linarith
    have p : Continuous (fun _ : ℝ => F (((m:ℝ)+1)*u) - L*u) := continuous_const
    have b := intervalIntegral.integral_mono_on (μ:=volume) step
      (p.intervalIntegrable _ _) (c.intervalIntegrable _ _) (by
        intro a ha
        have q := lip a _ (le_trans (by positivity) ha.1) ha.2 fit
        have r : ((m:ℝ)+1)*u-a ≤ u := by linarith [ha.1]
        linarith only [q,mul_le_mul_of_nonneg_left r hL])
    rw [intervalIntegral.integral_const,smul_eq_mul] at b
    have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (c.intervalIntegrable 0 ((m:ℝ)*u)) (c.intervalIntegrable _ (((m:ℝ)+1)*u))
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ,←add]
    linarith only [b,ih fit']

lemma mesh_cap (F : ℝ → ℝ) (c : Continuous F) {L u x : ℝ} (hu : 0 < u)
    (hL : 0 ≤ L) (hi : x ≤ 1)
    (lip : ∀ a b, 0 ≤ a → a ≤ b → b ≤ x → F b ≤ F a + L*(b-a))
    (non : ∀ t, 0 ≤ t → t ≤ x → 0 ≤ F t)
    (m : ℕ) (fit : (m:ℝ)*u ≤ x) :
    u * ∑ j ∈ Icc 1 m, F ((j:ℝ)*u) ≤ (∫ t in (0:ℝ)..x, F t) + L*u := by
  have main := mesh_bound F c hu hL lip m fit
  have pos := intervalIntegral.integral_nonneg (f:=F) (μ:=volume) fit
    (fun t ht => non t ((by positivity : 0 ≤ (m:ℝ)*u).trans ht.1) ht.2)
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (c.intervalIntegrable 0 ((m:ℝ)*u)) (c.intervalIntegrable _ x)
  have le := mul_le_of_le_one_left (mul_nonneg hL hu.le) (fit.trans hi)
  linarith only [main,pos,add,le]

theorem inner_mesh {x u : ℝ} (hu : 0 < u) (hi : x ≤ 1)
    {j : ℕ} (pos : 0 < j) (fit : (j:ℝ)*u ≤ x) :
    (∑ k ∈ Ico 1 j, f (x-(k:ℝ)*u))/(j:ℝ) ≤ G x ((j:ℝ)*u) + 2*u := by
  have c : Continuous (fun t => f (x-t)) := by unfold f; fun_prop
  have jp : (0:ℝ) < j := by positivity
  have ju := mul_pos jp hu
  have h := mesh_bound _ c hu (show (0:ℝ) ≤ 2 by norm_num)
    (fun a b _ hab _ => one_sided x hab) j fit
  have lt : (∑ k ∈ Ico 1 j, f (x-(k:ℝ)*u)) ≤ ∑ k ∈ Icc 1 j, f (x-(k:ℝ)*u) := by
    apply sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
    intro i hi' _
    have q : (i:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hi').2
    exact (shifted_range (by positivity)
      ((mul_le_mul_of_nonneg_right q hu.le).trans fit) hi).1
  have g := intervalIntegral.integral_comp_mul_right (a:=(0:ℝ)) (b:=1)
    (fun t => f (x-t)) ju.ne'
  simp only [zero_mul,one_mul,inner,smul_eq_mul] at g
  have eq := congrArg (fun r : ℝ => ((j:ℝ)*u)*r) g
  dsimp only at eq
  rw [←mul_assoc,mul_inv_cancel₀ ju.ne',one_mul] at eq
  rw [←eq] at h
  apply (div_le_iff₀ jp).mpr
  apply le_of_mul_le_mul_left _ hu
  linarith only [mul_le_mul_of_nonneg_left lt hu.le,h]

end
end ArcColour
