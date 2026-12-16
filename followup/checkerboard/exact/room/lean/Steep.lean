import Margins

namespace Board.Profile
noncomputable section
variable (u : Profile)

/-- Two local bounds used to quantify how fast the price rises off the contacts. -/
def Tight : Prop := 0.8661 ≤ 2*u.l-u.g ∧ u.h+u.l ≤ 0.8591

theorem Exact.tight {v : Profile} {r : Root} (a : v.Exact r) : v.Tight := by
  have lo := r.lo
  have hi := r.hi
  norm_num [B,H,L] at lo hi
  have l : 0.57609 ≤ r.t := by linarith
  have h : r.t ≤ 0.57610 := by linarith
  have l' := pow_le_pow_left₀ (show 0 ≤ (0.57609:ℝ) by norm_num) l 2
  have h' := pow_le_pow_left₀ (show 0 ≤ r.t by linarith) h 2
  unfold Tight
  rw [a.hl,a.hh,a.hg]
  constructor <;> linarith only [l,h,l',h']

theorem raw_small (nu : u.Tight) (v : ℝ) (hv : v ≤ 0.8621) :
    u.rawQ v ≤ u.priceQ v := u.raw_le v (by linarith only [hv,nu.1])

theorem strong_g (nu : u.Tight) (v w : ℝ) (hv : v ≤ 0.8621)
    (hw : 0 ≤ w) (q : u.priceQ v ≤ u.rawQ v + w) :
    v ≤ u.g + 500*w := by
  rcases le_total v u.g with a|a
  · linarith
  have r := mul_le_mul_of_nonneg_left
    (show 0.004 ≤ 2*u.l-u.g-v by linarith only [hv,nu.1]) (sub_nonneg.mpr a)
  rw [u.rq] at q
  linarith only [r,q,u.posQ v]

theorem strong_bands (v w : ℝ) (hw : 0 ≤ w)
    (q : u.priceQ v ≤ u.rawQ v + w) :
    v ≤ u.e + 100*w ∨ u.f ≤ v + 100*w := by
  have c := u.chord v
  rcases le_total v u.p with a|a
  · left
    rcases le_total v u.e with b|b
    · linarith
    have r := mul_le_mul_of_nonneg_left
      (show 0.02 ≤ u.f-v by unfold f; linarith only [a,u.bh.1]) (sub_nonneg.mpr b)
    linarith only [c,u.line_le v,r,q]
  right
  rcases le_total u.f v with b|b
  · linarith
  have r := mul_le_mul_of_nonneg_right
    (show 0.02 ≤ v-u.e by unfold e; linarith only [a,u.bh.1]) (sub_nonneg.mpr b)
  linarith only [c,u.line_le v,r,q]

theorem strong_low (x v w : ℝ) (hw : 0 ≤ w) (xv : x ≤ v) (px : u.p ≤ x + 20*w)
    (q : u.priceQ v ≤ u.rawQ v + w) : u.f ≤ v + 200*w := by
  rcases u.strong_bands v w hw q with h|h
  · unfold e at h
    unfold f
    linarith only [px,xv,h,hw]
  linarith only [hw,h]

theorem strong_chord (nu : u.Tight) (v w : ℝ) (hv : v ≤ 0.8621) (hw : 0 ≤ w)
    (q : u.priceQ v ≤ u.lineQ v + w) :
    u.e ≤ v + 100*w ∧ v ≤ u.f + 100*w := by
  have c := u.chord v
  have r := u.raw_small nu v hv
  have ef : 0.02 ≤ u.f-u.e := by unfold e f; linarith only [u.bh.1]
  constructor
  · rcases le_total u.e v with h|h
    · linarith
    have a := mul_le_mul_of_nonneg_left
      (show 0.02 ≤ u.f-v by linarith only [ef,h]) (sub_nonneg.mpr h)
    linarith only [c,r,a,q]
  rcases le_total v u.f with h|h
  · linarith
  have a := mul_le_mul_of_nonneg_right
    (show 0.02 ≤ v-u.e by linarith only [ef,h]) (sub_nonneg.mpr h)
  linarith only [c,r,a,q]

theorem central_price (v : ℝ) (a : 0.002 ≤ v-u.c+u.j)
    (b : 0.002 ≤ u.d-v+u.j) : u.lineP v ≤ u.priceP v ∧
    ∀ w : ℝ, 0 ≤ w → u.priceP v ≤ u.lineP v+w →
        u.c ≤ v + 500*w ∧ v ≤ u.d + 500*w := by
  rcases le_total v u.c with h|h
  · have r := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h)
    have l := u.low_left v
    unfold leftP at l
    have s := mul_nonneg (show 0 ≤ (0.002:ℝ) by norm_num) (sub_nonneg.mpr h)
    refine ⟨by linarith only [s,r,l],?_⟩
    intro w hw hw'
    exact ⟨by linarith only [r,l,hw'],by linarith only [hw,h,u.cd]⟩
  rcases le_total u.d v with k|k
  · have r := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr k)
    have l := u.low_right v
    unfold rightP at l
    have s := mul_nonneg (show 0 ≤ (0.002:ℝ) by norm_num) (sub_nonneg.mpr k)
    refine ⟨by linarith only [s,r,l],?_⟩
    intro w hw hw'
    exact ⟨by linarith only [hw,h],by linarith only [r,l,hw']⟩
  refine ⟨(u.middleP v h k).ge,?_⟩
  intro w hw _
  exact ⟨by linarith,by linarith⟩

end
end Board.Profile
