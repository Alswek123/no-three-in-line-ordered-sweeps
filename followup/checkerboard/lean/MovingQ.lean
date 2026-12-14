import MovingP

/-! Convex axial prices on the full interval of perturbations. -/
namespace Board.Profile
noncomputable section
variable (u : Profile)

theorem line_below : u.lineQ u.g ≤ 0 := by
  have q := u.line_le u.g
  rw [u.q_out _ le_rfl (.inr (by unfold f; linarith [u.bp.2,u.bh.2,u.bg.1])),
    rq,sub_self,zero_mul,zero_div] at q
  exact q

theorem moveQ_formula {s : ℝ} (hs : -u.back ≤ s) (x : ℝ) :
    u.moveQ s x = max (u.lineQ x+s*(u.g-x))
      ((u.back+s)*u.starQ x+(u.starQ x)^2/2) := by
  have hg : u.g ≤ u.l := by linarith [u.bg.2,u.bl.1]
  rcases le_total x u.g with h|h
  · have p : 0 ≤ u.rawQ x := by
      rw [rq]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    rw [moveQ,starQ,max_eq_left (sub_nonneg.mpr h),priceQ,min_eq_left (h.trans hg),
      max_assoc,show max 0 (max (u.lineQ x) (u.rawQ x)) = max (u.lineQ x) (u.rawQ x)
        from max_eq_right (p.trans (le_max_right _ _)),← max_add_add_right]
    unfold rawQ back
    congr 1
    ring
  have b (t : ℝ) (v : 0 ≤ u.l+t-u.p) : u.lineQ x+t*(u.g-x) ≤ 0 := by
    have w := u.line_below
    unfold lineQ at w ⊢
    linarith only [w,mul_nonneg v (sub_nonneg.mpr h)]
  have k : u.lineQ x ≤ 0 := by linarith only [b 0 (by linarith [u.pl])]
  have z : u.rawQ (min x u.l) ≤ 0 := by
    rw [rq]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_min h hg)) (by linarith [min_le_right x u.l])) (by norm_num)
  have l := b s (by unfold back at hs; linarith [u.bp.2,u.bg.1])
  rw [moveQ,starQ,max_eq_right (sub_nonpos.mpr h),priceQ,max_eq_left k,max_eq_left z]
  simp [max_eq_right l]

theorem moveQ_pos {s : ℝ} (hs : -u.back ≤ s) (x : ℝ) : 0 ≤ u.moveQ s x := by
  rw [u.moveQ_formula hs]
  exact le_trans (add_nonneg (mul_nonneg (by linarith) (le_max_right _ _))
    (div_nonneg (sq_nonneg _) (by norm_num))) (le_max_right _ _)

theorem moveQ_mid {s : ℝ} (hs : -u.back ≤ s) (x y : ℝ) :
    2*u.moveQ s (1-|x|) ≤ u.moveQ s (1-|x+y|)+u.moveQ s (1-|x-y|) := by
  have h := abs_mid x y
  simp only [u.moveQ_formula hs]
  apply max_mid
  · have v : 0 ≤ u.l+s-u.p := by unfold back at hs; linarith [u.bp.2,u.bg.1]
    unfold lineQ
    linarith only [mul_le_mul_of_nonneg_left h v]
  have t : 2*u.starQ (1-|x|) ≤ u.starQ (1-|x+y|)+u.starQ (1-|x-y|) := by
    unfold starQ
    convert hinge_mid h (1-u.g) using 1 <;> ring_nf
  have z : 0 ≤ 2*u.starQ (1-|x|) := mul_nonneg (by norm_num) (le_max_right _ _)
  linarith only [sq_nonneg (u.starQ (1-|x+y|)-u.starQ (1-|x-y|)),
    pow_le_pow_left₀ z t 2,
    mul_le_mul_of_nonneg_left t (show 0 ≤ u.back+s by linarith)]

end
end Board.Profile
