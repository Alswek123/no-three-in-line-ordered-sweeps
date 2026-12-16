import Optimum

/-!
The two polynomial cancellations in `Dual` have quantitative converses.
We use the coordinates x,z of Board.Covers. Prices are unnormalised.
-/

namespace Board.Profile
noncomputable section
variable (u : Profile)

def Narrow : Prop := 0.795 ≤ u.l ∧ u.l ≤ 0.796

theorem balanced_target (b : u.balanced) : u.targetQ = u.target := by
  unfold balanced at b
  unfold targetQ
  linarith only [b]

theorem low_left (x : ℝ) : u.leftP x ≤ u.priceP x := by
  linarith only [(u.push x x).1,u.gain_ge (x-u.c)]

theorem low_right (x : ℝ) : u.rightP x ≤ u.priceP x := by
  linarith only [(u.push x x).2,u.gain_ge (u.d-x)]

theorem option_diff (x : ℝ) :
    u.rightP x - u.leftP x = (1-u.l)*(2*x-1-u.p) := by
  unfold rightP leftP d c j
  ring

theorem gain_linear (t : ℝ) (ht : 0 ≤ t) : 0.05*t ≤ u.gain t := by
  have pj' : 0.05 ≤ u.j := by unfold j; linarith only [u.bh.2,u.bl.2]
  unfold gain loss
  rw [min_eq_right ht]
  rcases le_total t (2*u.h) with h|h
  · rw [min_eq_right (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right pj' ht,sq_nonneg t]
  rw [min_eq_left (sub_nonpos.mpr h)]
  have b := mul_le_mul_of_nonneg_right pj' ht
  have c := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*u.h+u.j by linarith [u.bh.1,u.pj])
  have d := mul_nonneg ht (show 0 ≤ 2*u.h by linarith [u.bh.1])
  linarith only [b,c,d]

theorem outer_bounds (x z w : ℝ) (hw : 0 ≤ w)
    (a : u.priceP x ≤ u.leftP x + w) (b : u.priceP z ≤ u.rightP z + w) :
    u.p ≤ x + 20*w ∧ x ≤ u.c + 20*w ∧ u.d ≤ z + 20*w := by
  refine ⟨?_,?_,?_⟩
  · rcases le_total u.p x with h|h
    · linarith
    rw [u.lp] at a
    have r := mul_le_mul_of_nonneg_left
      (show 0.05 ≤ 2*u.l-x-u.p by linarith only [u.bl.1,u.bp.2,h]) (sub_nonneg.mpr h)
    linarith only [r,a,u.posP x]
  · rcases le_total x u.c with h|h
    · linarith
    linarith only [a,(u.push x z).1,u.gain_linear _ (sub_nonneg.mpr h)]
  · rcases le_total u.d z with h|h
    · linarith
    linarith only [b,(u.push x z).2,u.gain_linear _ (sub_nonneg.mpr h)]

theorem outer_eq (x z : ℝ) (px : u.p ≤ x) (xc : x ≤ u.c) (dz : u.d ≤ z) (z1 : z ≤ 1) :
    u.priceP x = u.leftP x ∧ u.priceP z = u.rightP z := by
  constructor
  · rw [u.left x xc, max_eq_right]
    rw [u.lp]
    unfold c at xc
    exact mul_nonneg (sub_nonneg.mpr px) (by linarith only [xc,u.bp.2,u.bh.1,u.bl.1])
  rw [u.right z dz, max_eq_right]
  rw [u.rp]
  exact add_nonneg (add_nonneg u.posBase.le
    (mul_nonneg (sub_nonneg.mpr u.pl.le) (sub_nonneg.mpr u.cd)))
    (mul_nonneg (sub_nonneg.mpr dz) (by linarith))

theorem q_zero (v : ℝ) (hg : u.g ≤ v) : u.priceQ v = 0 := by
  have hl : u.g ≤ u.l := by linarith [u.bg.2,u.bl.1]
  have hf : u.f ≤ u.g := by unfold f; linarith [u.bp.2,u.bh.2,u.bg.1]
  have a : u.rawQ (min v u.l) ≤ 0 := by
    rw [rq]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_min hg hl)) (by linarith [min_le_right v u.l])) (by norm_num)
  have b : u.lineQ v ≤ 0 := by
    have b' := u.line_le u.g
    rw [u.q_out u.g le_rfl (.inr hf),rq,sub_self,zero_mul,zero_div] at b'
    unfold lineQ at b' ⊢
    linarith only [b',mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u.pl.le) (sub_nonneg.mpr hg)]
  unfold priceQ
  rw [max_eq_left b,max_eq_left a]

theorem q_line (v : ℝ) (he : u.e ≤ v) (hf : v ≤ u.f) : u.priceQ v = u.lineQ v := by
  have hg : v ≤ u.g := by unfold f at hf; linarith only [hf,u.bp.2,u.bh.2,u.bg.1]
  have hl : v ≤ u.l := by linarith only [hg,u.bg.2,u.bl.1]
  have a : 0 ≤ u.rawQ v := by
    rw [rq]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith [u.bl.1,u.bg.2])) (by norm_num)
  have b : u.rawQ v ≤ u.lineQ v := by
    linarith only [u.chord v,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hf)]
  unfold priceQ
  rw [min_eq_left hl,max_eq_right (a.trans b),max_eq_left b]

end
end Board.Profile
