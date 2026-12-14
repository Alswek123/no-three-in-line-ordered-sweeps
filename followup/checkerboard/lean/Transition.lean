import Slot
import TwoDistances
import Full

/-! In the transition region one diagonal line is clipped. The remaining
quadratic and the chord give two bounds that fit a single circle cost. -/
namespace Board.Profile
noncomputable section
variable (u : Profile) {r : Root}

theorem from_lineP (x : ℝ) :
    u.lineP x + u.j*u.distP x - (u.distP x)^2 ≤ u.priceP x := by
  rcases le_total x u.c with h|h
  · rw [u.dist_before h,u.left _ h]
    apply le_trans _ (le_max_right _ _)
    unfold leftP
    exact le_of_eq (by ring)
  rcases le_total x u.d with k|k
  · rw [u.dist_within h k,u.middleP x h k]
    simp
  rw [u.dist_after k,u.right _ k]
  apply le_trans _ (le_max_right _ _)
  unfold rightP
  exact le_of_eq (by ring)

theorem from_lineQ {x : ℝ} (h : x ≤ u.g) :
    u.lineQ x+((x-u.p)^2-u.notch^2)/2 ≤ u.priceQ x := by
  apply le_trans _ (u.raw_le x (by linarith [u.bg.2,u.bl.1]))
  have k := u.chord x
  unfold e f at k
  unfold notch
  linarith only [k]

theorem crossing (a : u.Exact r) {s v t S : ℝ} (h : 0 ≤ t) (room : u.Room s v t) (z : v^2 ≤ t^2)
    (one : u.j*t-(v^2+t^2)/2 ≤ S)
    (two : u.j*t-(v^2+t^2)/2+(s^2-u.notch^2)/2 ≤ S) :
    u.phi t ≤ S := by
  rcases le_total t u.sep with k|k
  · rw [u.phi_base a.bal h k]
    unfold fee shortFee longFee
    apply max_le
    · linarith only [z,one]
    linarith only [two,room.1]
  have e := u.subadd_phi a u.sep (t-u.sep)
  rw [u.phi_sep a.bal,zero_add,show u.sep+(t-u.sep) = t by ring] at e
  linarith only [e,u.right_slope (sub_nonneg.mpr k),room.2,u.end_value a.bal,two]

theorem transition (a : u.Exact r) {x z : ℝ} (xz : x ≤ z) (h : x+z-1 ≤ u.g)
    (g : u.g ≤ 1+x-z) (p : 1 ≤ x+z) :
    u.phi (u.slope-u.starSum x z) ≤ u.spend x z-u.target := by
  have xh : u.p ≤ x := by linarith [u.bg.1,u.bp.2]
  have zh := xh.trans xz
  have e : u.slope-u.starSum x z = u.distP x+u.distP z := by
    unfold starSum starP starQ slope
    rw [max_eq_right (sub_nonpos.mpr xh),max_eq_right (sub_nonpos.mpr zh),
      max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr g)]
    unfold c
    ring
  have q : u.lineQ (x+z-1) ≤ u.priceQ (x+z-1) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  rw [e]
  have w : (u.distP x-u.distP z)^2 ≤ (u.distP x+u.distP z)^2 := by
    linarith only [mul_nonneg (u.dist_pos x) (u.dist_pos z)]
  apply u.crossing a (add_nonneg (u.dist_pos x) (u.dist_pos z)) (u.room xz g) w
  · unfold spend
    linarith only [u.from_lineP x,u.from_lineP z,q,u.posQ (1+x-z),u.linear_contact x z]
  unfold spend
  linarith only [u.from_lineP x,u.from_lineP z,u.from_lineQ h,u.posQ (1+x-z),
    u.linear_contact x z]

theorem site_phi (a : u.Exact r) {x z : ℝ} (xz : x ≤ z) (hz : z ≤ 1) (p : 1 ≤ x+z) :
    u.phi (u.slope-u.starSum x z) ≤ u.spend x z-u.target := by
  rcases le_total (1+x-z) u.g with h|h
  · exact u.close_q a hz (by linarith [u.bp.2]) h
  rcases le_total (x+z-1) u.g with q|q
  · exact u.transition a xz q h p
  exact u.above_q a xz hz q

end
end Board.Profile
