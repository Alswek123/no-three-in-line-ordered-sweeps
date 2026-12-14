import Defect

/-! Residues of individual unused line slots. -/
namespace Board.Profile
noncomputable section
variable (u : Profile) {r : Root}

theorem back_high (a : u.Exact r) : u.back ≤ 0.072 := by
  unfold back
  linarith [a.narrow.2,u.bg.1]

theorem cheap (a : u.Exact r) (x : ℝ) : u.phi x ≤ 0.003 := by
  linarith only [u.max_fee a x,pow_le_pow_left₀ u.back_pos.le (u.back_high a) 2]

theorem line_large (a : u.Exact r) : 0.347 ≤ u.lineP u.d := by
  obtain ⟨lo,hi,_,_⟩ := u.bounds_cd
  have b := mul_le_mul (show 0.328 ≤ u.c-u.p by linarith [u.bp.2])
    (show 0.834 ≤ 2*u.l-u.c-u.p by linarith [a.narrow.1,u.bp.2]) (by norm_num)
    (sub_nonneg.mpr u.pc)
  have c := mul_le_mul (show 0.583 ≤ u.l-u.p by linarith [a.narrow.1,u.bp.2])
    (show 0.126 ≤ u.d-u.c by unfold d c; linarith [u.bh.1]) (by norm_num)
    (sub_nonneg.mpr u.pl.le)
  unfold lineP base
  linarith only [b,c]

theorem last_segment (a : u.Exact r) {x t : ℝ} (h : u.d ≤ t) (c : t ≤ x) (h₁ : x ≤ 1) :
    0.347+(t-u.d)*(2-u.d-t) ≤ u.priceP x := by
  rw [u.right _ (h.trans c),u.rp]
  apply le_trans _ (le_max_right _ _)
  linarith only [u.line_large a,mul_nonneg (sub_nonneg.mpr c) (show 0 ≤ 2-x-t by linarith)]

theorem above_q (a : u.Exact r) {x z : ℝ} (xz : x ≤ z) (hz : z ≤ 1) (hx : u.g ≤ x+z-1) :
    u.phi (u.slope-u.starSum x z) ≤ u.spend x z-u.target := by
  have k := u.bounds_cd.2.2.2
  have h₁ := u.last_segment a (show u.d ≤ 0.724 by linarith)
    (show 0.724 ≤ x by linarith [u.bg.1]) (xz.trans hz)
  have h₂ := u.last_segment a (show u.d ≤ 0.862 by linarith)
    (show 0.862 ≤ z by linarith [u.bg.1]) hz
  have p := mul_le_mul (show 0.053 ≤ 0.724-u.d by linarith)
    (show 0.605 ≤ 2-u.d-0.724 by linarith) (by norm_num) (by linarith)
  have q := mul_le_mul (show 0.191 ≤ 0.862-u.d by linarith)
    (show 0.467 ≤ 2-u.d-0.862 by linarith) (by norm_num) (by linarith)
  apply le_trans (u.cheap a _)
  unfold spend
  linarith only [p,q,h₁,h₂,u.posQ (x+z-1),u.posQ (1+x-z),a.target_upper]

theorem holeP (a : u.Exact r) {x : ℝ} (hx : x ≤ 1) : u.phi (-u.starP x) ≤ u.priceP x := by
  rcases le_total x u.c with h|h
  · rcases le_total x u.p with p|p
    · rw [starP,u.dist_before h,max_eq_left (sub_nonneg.mpr p),
          show -(x+u.c-2*u.p-(u.c-x)+2*(u.p-x))=0 by ring,u.phi_zero a.bal]
      exact u.posP x
    have e : u.starP x = 2*(x-u.p) := by
      rw [starP,u.dist_before h,max_eq_right (sub_nonpos.mpr p)]
      ring
    rw [e,u.left _ h,u.lp]
    apply le_trans _ (le_max_right _ _)
    refine le_trans (u.left_slope a.bal (by linarith only [p])) ?_
    unfold back
    linarith only [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ 2*u.g-x-u.p by
      linarith [u.bg.1,u.bp.2,u.bounds_cd.2.1])]
  refine le_trans (u.cheap a _) ?_
  rcases le_total x u.d with k|k
  · rw [u.middleP _ h k]
    have u₁ := mul_nonneg (sub_nonneg.mpr u.pl.le) (sub_nonneg.mpr h)
    have u₂ := mul_le_mul (show 0.328 ≤ u.c-u.p by linarith [u.bp.2,u.bounds_cd.1])
      (show 0.834 ≤ 2*u.l-u.c-u.p by linarith [a.narrow.1,u.bp.2,u.bounds_cd.2.1])
      (by norm_num) (sub_nonneg.mpr u.pc)
    unfold lineP base
    linarith only [u₁,u₂]
  have t := u.last_segment a le_rfl k hx
  linarith only [t]

theorem holeQ (a : u.Exact r) (x : ℝ) : u.phi (-u.starQ x) ≤ u.priceQ x := by
  rcases le_total u.g x with h|h
  · rw [starQ,max_eq_right (sub_nonpos.mpr h),neg_zero,u.phi_zero a.bal]
    exact u.posQ _
  rw [starQ,max_eq_left (sub_nonneg.mpr h)]
  refine le_trans (u.left_slope a.bal (by linarith only [h])) (le_trans ?_
    (u.raw_le x (by linarith [u.bl.1,u.bg.2])))
  unfold back rawQ
  linarith only [sq_nonneg (u.g-x)]

end
end Board.Profile
