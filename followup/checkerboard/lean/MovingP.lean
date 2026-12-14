import SlotSum

/-! Curvature of the perturbed diagonal prices up to the endpoint slopes
of the circle cost. Only arguments at most 1 are needed. -/
namespace Board.Profile
noncomputable section
variable (u : Profile)

def moveP (s x : ℝ) := u.priceP x+s*u.starP x
def moveQ (s x : ℝ) := u.priceQ x+s*u.starQ x

theorem moved_left {s x : ℝ} (hs : -u.back ≤ s) (hx : x ≤ u.c) :
    u.moveP s x = max 0 ((x-u.p)*(2*(u.l+s)-x-u.p)) := by
  have h : 0 ≤ 2*(u.l+s)-x-u.p := by
    unfold back at hs
    linarith [u.bounds_cd.2.1,u.bp.2,u.bg.1]
  have b : 0 ≤ 2*u.l-x-u.p := by linarith [u.bounds_cd.2.1,u.bp.2,u.bl.1]
  rw [moveP,u.left x hx,u.lp,starP,u.dist_before hx]
  rcases le_total x u.p with p|p
  · rw [max_eq_left (sub_nonneg.mpr p),
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p) b),
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p) h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr p),max_eq_right (mul_nonneg (sub_nonneg.mpr p) b),
     max_eq_right (mul_nonneg (sub_nonneg.mpr p) h)]
  ring

theorem moved_at {s x : ℝ} (hs : -u.back ≤ s) (hx : u.c ≤ x) :
    0 ≤ u.lineP x+s*(x+u.c-2*u.p) := by
  unfold back at hs
  have c := mul_nonneg (sub_nonneg.mpr u.pc)
    (show 0 ≤ 2*(u.l+s)-u.c-u.p by linarith [u.bounds_cd.2.1,u.bp.2,u.bg.1])
  have d := mul_nonneg (show 0 ≤ u.l+s-u.p by linarith [u.bg.1,u.bp.2]) (sub_nonneg.mpr hx)
  unfold lineP base
  linarith only [c,d]

theorem moved_middle {s x : ℝ} (hs : -u.back ≤ s) (hx : u.c ≤ x) (hz : x ≤ u.d) :
    u.moveP s x = max 0 (u.lineP x+s*(x+u.c-2*u.p)) := by
  rw [moveP,u.middleP _ hx hz,starP,u.dist_within hx hz,
    max_eq_right (sub_nonpos.mpr (u.pc.trans hx)),max_eq_right (u.moved_at hs hx)]
  ring

theorem moved_right {s x : ℝ} (hs : -u.back ≤ s) (hx : u.d ≤ x) (hz : x ≤ 1) :
    u.moveP s x = max 0 (u.lineP u.d+s*(1-u.p)+(x-u.d)*(2-u.d-x)) := by
  have h : 0 ≤ u.lineP u.d := (u.middleP u.d u.cd le_rfl) ▸ u.posP u.d
  have v := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2-u.d-x by linarith)
  have d : u.d+u.c-2*u.p = 1-u.p := by unfold d c; ring
  have m := u.moved_at hs u.cd
  rw [d] at m
  rw [moveP,u.right _ hx,u.rp,max_eq_right (add_nonneg h v),starP,u.dist_after hx,
    max_eq_right (sub_nonpos.mpr (u.pc.trans (u.cd.trans hx))),max_eq_right (add_nonneg m v)]
  linarith only [congrArg (fun t => s*t) d]

def raised (s t : ℝ) :=
  u.lineP u.d+s*(1-u.p)+(1-u.d)^2 +
  (u.j-s)*(max (t-(1-u.d)) 0+max (t-(1-u.c)) 0) +
  capSq (u.d-u.c) (t-(1-u.d))

theorem raised_eq {s t : ℝ} (hs : -u.back ≤ s) (ht : 0 ≤ t) :
    u.moveP s (1-t)+t^2 = max (t^2) (u.raised s t) := by
  have cd := u.cd
  have E (x : ℝ) : max (0:ℝ) x + t^2 = max (t^2) (x+t^2) := by
    rw [← max_add_add_right,zero_add]
  rcases le_total t (1-u.d) with a|a
  · rw [u.moved_right hs (by linarith) (by linarith),E]
    unfold raised capSq ramp
    rw [max_eq_right (sub_nonpos.mpr a),max_eq_right (show t-(1-u.c) ≤ 0 by linarith),
       min_eq_left (sub_nonneg.mpr cd)]
    congr 1
    ring
  rcases le_total t (1-u.c) with b|b
  · rw [u.moved_middle hs (by linarith) (by linarith),E]
    unfold raised capSq ramp
    rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr b),
        min_eq_left (show t-(1-u.d) ≤ u.d-u.c by linarith)]
    unfold lineP j d c
    congr 1
    ring
  rw [u.moved_left hs (by linarith),E]
  unfold raised capSq ramp
  rw [max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr b),
      min_eq_right (show u.d-u.c ≤ t-(1-u.d) by linarith)]
  unfold lineP base j c d
  congr 1
  ring

theorem moveP_mid {s : ℝ} (hs : -u.back ≤ s) (he : s ≤ u.j) (x y : ℝ) :
    2*u.moveP s (1-|x|) ≤ u.moveP s (1-|x+y|)+u.moveP s (1-|x-y|)+2*y^2 := by
  have h := abs_mid x y
  have b : 2*u.raised s |x| ≤ u.raised s |x+y|+u.raised s |x-y| := by
    have m := add_le_add (hinge_mid h (1-u.d)) (hinge_mid h (1-u.c))
    have t := mul_le_mul_of_nonneg_left m (sub_nonneg.mpr he)
    have v := capSq_mid (sub_nonneg.mpr u.cd)
      (show 2*(|x|-(1-u.d)) ≤ |x+y|-(1-u.d)+(|x-y|-(1-u.d)) by linarith only [h])
    unfold raised
    linarith only [t,v]
  have a : 2*|x|^2 ≤ |x+y|^2+|x-y|^2 := by
    simp only [sq_abs]
    nlinarith [sq_nonneg y]
  have v := max_mid a b
  rw [← u.raised_eq hs (abs_nonneg _),← u.raised_eq hs (abs_nonneg _),
    ← u.raised_eq hs (abs_nonneg _),sq_abs,sq_abs,sq_abs] at v
  linarith only [v,sq_nonneg y]

theorem moveP_pos {s x : ℝ} (hs : -u.back ≤ s) (hx : x ≤ 1) : 0 ≤ u.moveP s x := by
  have t := (u.raised_eq hs (sub_nonneg.mpr hx)).symm
  rw [sub_sub_cancel] at t
  linarith only [t,le_max_left ((1-x)^2) (u.raised s (1-x))]

end
end Board.Profile
