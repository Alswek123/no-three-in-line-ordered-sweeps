import CircleSum

/-! The two price derivatives and their gains at sites and at unused slots. -/
namespace Board.Profile
noncomputable section
variable (u : Profile) {r : Root}

def distP (x : ℝ) := max (u.c-x) 0+max (x-u.d) 0
def starP (x : ℝ) := x+u.c-2*u.p-u.distP x+2*max (u.p-x) 0
def starQ (x : ℝ) := max (u.g-x) 0
def spend (x z : ℝ) :=
  u.priceP x+u.priceP z+u.priceQ (x+z-1)+u.priceQ (1+x-z)
def starSum (x z : ℝ) :=
  u.starP x+u.starP z+u.starQ (x+z-1)+u.starQ (1+x-z)
def change (x : ℝ) := max x 0+max (x-2*u.h) 0

theorem dist_before {x : ℝ} (h : x ≤ u.c) : u.distP x = u.c-x := by
  unfold distP
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr (h.trans u.cd)),add_zero]

theorem dist_after {x : ℝ} (h : u.d ≤ x) : u.distP x = x-u.d := by
  unfold distP
  rw [max_eq_right (sub_nonpos.mpr (u.cd.trans h)),max_eq_left (sub_nonneg.mpr h),zero_add]

theorem dist_within {x : ℝ} (h : u.c ≤ x) (k : x ≤ u.d) : u.distP x = 0 := by
  unfold distP
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr k),add_zero]

theorem dist_pos (x : ℝ) : 0 ≤ u.distP x := add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem moved_up (x : ℝ) :
    u.starP x = 2*(x-u.p)+2*max (u.p-x) 0-u.change (x-u.c) := by
  have o : x-u.c-2*u.h=x-u.d := by unfold c d; ring
  unfold starP distP change
  rw [o]
  rcases le_total x u.c with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

theorem moved_down {z : ℝ} (h : u.p ≤ z) : u.starP z = 1-u.p-u.change (u.d-z) := by
  have o : u.d-z-2*u.h=u.c-z := by unfold c d; ring
  have t : u.c+u.d = 1+u.p := by unfold c d; ring
  unfold starP distP change
  rw [o,max_eq_right (sub_nonpos.mpr h)]
  rcases le_total z u.d with v|v
  · rw [max_eq_left (sub_nonneg.mpr v),max_eq_right (sub_nonpos.mpr v)]
    linarith only [t]
  rw [max_eq_left (sub_nonneg.mpr v),max_eq_right (sub_nonpos.mpr v)]
  linarith only [t]

theorem p_moves (x : ℝ) : u.j*u.change x ≤ u.gain x := by
  have h := u.bh.1
  unfold change gain loss
  rcases le_total x 0 with p|p
  · rw [max_eq_right p,max_eq_right (show x-2*u.h ≤ 0 by linarith),
      min_eq_left p,min_eq_right (show 0 ≤ 2*u.h-x by linarith)]
    simp
  rw [max_eq_left p,min_eq_right p]
  rcases le_total x (2*u.h) with b|b
  · rw [max_eq_right (sub_nonpos.mpr b),min_eq_right (sub_nonneg.mpr b)]
    linarith only [sq_nonneg x]
  rw [max_eq_left (sub_nonneg.mpr b),min_eq_left (sub_nonpos.mpr b)]
  linarith only [sq_nonneg u.h,mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ u.h by linarith)]

theorem positive_change (x : ℝ) : 0 ≤ u.change x :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem bounds_cd :
    0.54 ≤ u.c ∧ u.c ≤ 0.544 ∧ 0.668 ≤ u.d ∧ u.d ≤ 0.671 := by
  unfold c d
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [u.bp.1,u.bp.2,u.bh.1,u.bh.2]

theorem pc : u.p ≤ u.c := by linarith [u.bounds_cd.1,u.bp.2]

theorem clip_line (x : ℝ) :
    u.leftP x+u.gain (x-u.c)+2*u.back*max (u.p-x) 0 ≤ u.priceP x := by
  rcases le_total u.p x with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
    exact (u.push x x).1
  have v := h.trans u.pc
  have G : u.gain (x-u.c) = 0 := by
    unfold gain loss
    rw [min_eq_left (sub_nonpos.mpr v),
      min_eq_right (show 0 ≤ 2*u.h-(x-u.c) by linarith [u.bh.1])]
    simp
  rw [G,u.lp,max_eq_left (sub_nonneg.mpr h)]
  apply le_trans _ (u.posP x)
  unfold back
  linarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 2*u.g-u.p-x by linarith [u.bg.1,u.bp.2])]

theorem close_q (a : u.Exact r) {x z : ℝ} (hz : z ≤ 1) (pz : u.p ≤ z)
    (top : 1+x-z ≤ u.g) :
    u.phi (u.slope-u.starSum x z) ≤ u.spend x z-u.target := by
  have hq (y : ℝ) (hy : y ≤ u.g) : u.rawQ y ≤ u.priceQ y :=
    u.raw_le y (by linarith [u.bg.2,u.bl.1])
  have v : x+z-1 ≤ u.g := by linarith
  let t := u.change (x-u.c)+u.change (u.d-z)
  let s := 2*max (u.p-x) 0
  have eq : u.slope-u.starSum x z = (u.sep+t)+ -s := by
    unfold starSum starQ slope sep
    rw [u.moved_up x,u.moved_down pz,max_eq_left (sub_nonneg.mpr v),
        max_eq_left (sub_nonneg.mpr top)]
    unfold t s
    ring
  have pt : 0 ≤ t := add_nonneg (u.positive_change _) (u.positive_change _)
  have ps : 0 ≤ s := mul_nonneg (by norm_num) (le_max_right _ _)
  have q : u.targetQ=u.target := by
    have b := a.bal
    unfold balanced at b
    unfold targetQ
    linarith only [b]
  rw [eq]
  have w := u.subadd_phi a u.sep t
  rw [u.phi_sep a.bal] at w
  have pay := (u.subadd_phi a (u.sep+t) (-s)).trans
    (add_le_add (w.trans (add_le_add le_rfl (u.right_slope pt))) (u.left_slope a.bal (neg_nonpos.mpr ps)))
  unfold t s at pay
  unfold spend
  linarith only [pay,u.clip_line x,(u.push x z).2,u.contact x z,q,hq _ top,hq _ v,
    u.p_moves (x-u.c),u.p_moves (u.d-z)]

end
end Board.Profile
