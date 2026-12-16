import Steep

namespace Board.Profile
noncomputable section
variable (u : Profile)

def total (x z : ℝ) := u.priceP x + u.priceP z + u.priceQ (x+z-1) + u.priceQ (1+x-z)
def middle (x z : ℝ) : Prop := u.c ≤ x ∧ z ≤ u.d ∧ u.e ≤ x+z-1 ∧ x+z-1 ≤ u.f
def outer (x z : ℝ) : Prop := u.p ≤ x ∧ x ≤ u.c ∧ u.d ≤ z ∧
    (x+z-1 ≤ u.e ∨ u.f ≤ x+z-1) ∧ u.f ≤ 1+x-z ∧ 1+x-z ≤ u.g
def Locus (x z : ℝ) : Prop := x ≤ z ∧ z ≤ 1 ∧ 1 ≤ x+z ∧ (u.middle x z ∨ u.outer x z)

theorem at_locus (b : u.balanced) (x z : ℝ) (h : u.Locus x z) : u.total x z = u.target := by
  obtain ⟨xz,z1,_,h|h⟩ := h
  · obtain ⟨cx,zd,ex,xf⟩ := h
    have hi : u.g ≤ 1+x-z := by unfold c at cx; unfold d at zd; linarith only [cx,zd,u.bg.2,u.bh.2]
    unfold total
    rw [u.middleP _ cx (xz.trans zd),u.middleP _ (cx.trans xz) zd,u.q_line _ ex xf,
        u.q_zero _ hi,add_zero,u.linear_contact]
  obtain ⟨px,xc,dz,h,fy,yg⟩ := h
  have r := u.outer_eq x z px xc dz z1
  unfold total
  rw [r.1,r.2,u.q_out _ (by linarith only [yg,z1]) h,u.q_out _ yg (.inr fy),
    u.contact,u.balanced_target b]

def mid := (1+u.p)/2

theorem at_mid : u.Locus u.mid u.mid := by
  refine ⟨le_rfl,?_,?_,.inl ⟨?_,?_,?_,?_⟩⟩
  all_goals unfold mid
  all_goals try unfold c
  all_goals try unfold d
  all_goals try unfold e
  all_goals try unfold f
  all_goals linarith only [u.bp.1,u.bp.2,u.bh.1]

/-- Truncating the upper tail of the continued parabola costs little. -/
theorem raw_tail (nu : u.Tight) (v : ℝ) (v1 : v ≤ 1) :
    u.rawQ v ≤ u.priceQ v + (1-u.l) * max (v-0.8661) 0 := by
  rcases le_total v 0.8661 with h|h
  · rw [max_eq_right (by linarith only [h]),mul_zero,add_zero]
    exact u.raw_le v (h.trans nu.1)
  rw [max_eq_left (by linarith only [h]),u.rq]
  have r := mul_le_mul (show v-u.g ≤ 2*(1-u.l) by linarith only [v1,u.bg.1,u.bl.2])
    (show v-(2*u.l-u.g) ≤ v-0.8661 by linarith only [nu.1])
  rcases le_total v (2*u.l-u.g) with a|a
  · have q := u.raw_le v a
    rw [u.rq] at q
    linarith only [q,mul_nonneg (show 0 ≤ 1-u.l by linarith only [u.bl.2]) (sub_nonneg.mpr h)]
  have t := r (sub_nonneg.mpr a) (by linarith only [u.bl.2])
  linarith only [t,u.posQ v]

theorem high_loss (X Y : ℝ) (lo : 0.8621 ≤ Y)
    (far : 0.1399 ≤ |X-u.p|) (X1 : X ≤ 1) :
    |X-u.p| ≤ 500*((1-u.l) * (|X-u.p| - (1-Y) -
      max (X-0.8661) 0 - max (Y-0.8661) 0)) := by
  have h : 1-Y+max (Y-0.8661) 0 ≤ 0.1379 := by
    rcases le_total Y 0.8661 with a|a
    · rw [max_eq_right (sub_nonpos.mpr a)]
      linarith only [lo]
    rw [max_eq_left (sub_nonneg.mpr a)]
    norm_num
  have t : |X-u.p| ≤ 90*(|X-u.p|-(1-Y)-max (X-0.8661) 0-max (Y-0.8661) 0) := by
    rcases le_total X 0.8661 with a|a
    · rw [max_eq_right (sub_nonpos.mpr a)]
      linarith only [far,h]
    rw [max_eq_left (sub_nonneg.mpr a),abs_of_nonneg (show 0 ≤ X-u.p by linarith only [a,u.bp.2])]
    linarith only [X1,h,u.bp.2]
  have r := mul_le_mul_of_nonneg_right (show 0.18 ≤ 1-u.l by linarith only [u.bl.2])
    (show 0 ≤ |X-u.p|-(1-Y)-max (X-0.8661) 0-max (Y-0.8661) 0 by linarith only [t,far])
  linarith only [t,r]

theorem far_center (b : u.balanced) (nu : u.Tight) (x z w : ℝ)
    (xz : x ≤ z) (z1 : z ≤ 1) (lo : 0.8621 ≤ 1+x-z)
    (far : 0.1399 ≤ |x+z-1-u.p|) (bill : u.total x z ≤ u.target+w) :
    |x-u.mid| + |z-u.mid| ≤ 1000*w := by
  have hs := u.raw_tail nu (x+z-1) (by linarith)
  have hd := u.raw_tail nu (1+x-z) (by linarith)
  have ll := u.high_loss (x+z-1) (1+x-z) lo far (by linarith)
  have q := u.contact x z
  rw [u.balanced_target b] at q
  unfold total at bill
  rcases le_total u.p (x+z-1) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at ll far
    have r : 0 ≤ x-u.mid := by unfold mid; linarith only [far,lo]
    rw [abs_of_nonneg r,abs_of_nonneg (show 0 ≤ z-u.mid by linarith)]
    unfold mid
    have t : x+z-1-u.p ≤ 500*w := by
      linarith only [ll,q,bill,hs,hd,u.low_right x,u.low_right z,u.option_diff x]
    linarith only [t,far]
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at ll far
  have r : z-u.mid ≤ 0 := by unfold mid; linarith only [far,lo]
  rw [abs_of_nonpos (show x-u.mid ≤ 0 by linarith),abs_of_nonpos r]
  unfold mid
  have t : -(x+z-1-u.p) ≤ 500*w := by
    linarith only [ll,q,bill,hs,hd,u.low_left x,u.low_left z,u.option_diff z]
  linarith only [t,far]

end
end Board.Profile
