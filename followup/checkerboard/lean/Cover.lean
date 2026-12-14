import Dual

namespace Board.Profile
noncomputable section
variable (u : Profile)

def loss (t : ℝ) := min t 0 * (min t 0 + u.j)
def gain (t : ℝ) := t*(t+u.j)-u.loss t-u.loss (2*u.h-t)

theorem small_loss (t : ℝ) (ht : -u.j ≤ t) : u.loss t ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
  have := le_min ht (neg_nonpos.mpr u.pj.le)
  linarith

theorem big_gain (t : ℝ) (ht : 2*u.h ≤ t) : 2*u.h*(2*u.h+u.j) ≤ u.gain t := by
  have hp : 0 ≤ t := by linarith [u.bh.1]
  unfold gain loss
  rw [min_eq_right hp, min_eq_left (sub_nonpos.mpr ht)]
  linarith only [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 4*u.h+2*u.j by linarith [u.bh.1,u.pj])]

theorem gain_ge (t : ℝ) : 0 ≤ u.gain t := by
  rcases le_total (2*u.h) t with ht|ht
  · exact le_trans (mul_nonneg (by linarith [u.bh.1]) (by linarith [u.bh.1,u.pj])) (u.big_gain t ht)
  unfold gain loss
  rw [min_eq_right (sub_nonneg.mpr ht)]
  rcases le_total t 0 with h|h
  · rw [min_eq_left h]
    simp
  rw [min_eq_right h, zero_mul, sub_zero, sub_zero]
  exact mul_nonneg h (add_nonneg h u.pj.le)

theorem absorbs (t y : ℝ) (hy : u.l-u.g ≤ y-u.l)
    (ht : y-u.l ≤ t+u.j) (hb : y-u.l ≤ t+(u.l-u.g)) (hy1 : y ≤ 1) :
    u.rawQ y ≤ u.gain t := by
  have sq : u.rawQ y ≤ (y-u.l)^2/2 := by unfold rawQ; linarith [sq_nonneg (u.g-u.l)]
  have pos : 0 ≤ y-u.l := by linarith [u.bl.1,u.bg.2]
  rcases le_total (2*u.h) t with h|h
  · apply le_trans sq
    apply le_trans _ (u.big_gain t h)
    have ha := pow_le_pow_left₀ (show 0 ≤ y-u.l by linarith) (show y-u.l ≤ 2*u.h+u.j by unfold j; linarith) 2
    have hb := mul_nonneg (show 0 ≤ 2*u.h+u.j by linarith [u.bh.1,u.pj])
      (show 0 ≤ 2*u.h-u.j by unfold j; linarith [u.bh.1,u.bl.1])
    linarith only [ha,hb]
  have pt : 0 ≤ t := by linarith only [hb,hy]
  unfold gain loss
  rw [min_eq_right pt, min_eq_right (sub_nonneg.mpr h)]
  have hit := mul_le_mul (show y-u.l-(u.l-u.g) ≤ t by linarith only [hb])
    (show y-u.l+(u.l-u.g) ≤ 2*(t+u.j) by linarith only [hy,ht])
    (by linarith [u.bl.1,u.bg.2]) pt
  unfold rawQ
  linarith only [hit]

theorem push (x z : ℝ) :
    u.leftP x + u.gain (x-u.c) ≤ u.priceP x ∧
    u.rightP z + u.gain (u.d-z) ≤ u.priceP z := by
  unfold priceP
  constructor <;> apply le_trans _ (le_max_right _ _)
  · unfold leftP gain
    rw [show 2*u.h-(x-u.c) = u.d-x by unfold d c; ring]
    unfold loss
    exact le_of_eq (by ring)
  · unfold rightP gain
    rw [show 2*u.h-(u.d-z) = z-u.c by unfold d c; ring]
    unfold loss
    exact le_of_eq (by ring)

def linearZone (x z : ℝ) : Prop := u.c - 0.050 ≤ x ∧ z ≤ u.d + 0.050

open scoped Classical in
def localTarget (x z : ℝ) := if u.linearZone x z then u.target else u.targetQ

theorem cover_two (x z : ℝ) (hxz : x ≤ z) (hz : z ≤ 1) :
    u.localTarget x z ≤ u.priceP x + u.priceP z + u.priceQ (x+z-1) + u.priceQ (1+x-z) := by
  have lo : u.rawQ (x+z-1) ≤ u.priceQ (x+z-1) ∨ 2*u.l-u.g < x+z-1 := by
    exact or_iff_not_imp_right.mpr fun h => u.raw_le _ (le_of_not_gt h)
  have gen (hh : u.rawQ (1+x-z) ≤ u.priceQ (1+x-z)+u.gain (x-u.c)+u.gain (u.d-z))
      :
      u.targetQ ≤ u.priceP x + u.priceP z + u.priceQ (x+z-1) + u.priceQ (1+x-z) := by
    obtain ⟨s,t⟩ := u.push x z
    rcases lo with ll|ll
    · linarith only [ll,hh,s,t,u.contact x z]
    have hy : u.l ≤ 1+x-z := by linarith [u.bg.2,u.bl.1]
    have large : u.rawQ (x+z-1) + u.rawQ (1+x-z) ≤ u.gain (x-u.c) := by
      have ha : 0 ≤ x+z-1-u.l := by linarith [u.bg.2,u.bl.1]
      have hb : x+z-1-u.l ≤ 1+x-z-u.l := by linarith
      have hc := pow_le_pow_left₀ ha hb 2
      have hd := pow_le_pow_left₀ (sub_nonneg.mpr hy) (show 1+x-z-u.l ≤ 1-u.l by linarith) 2
      have he : 2*u.h*(2*u.h+u.j) + 0.04 ≤ u.gain (x-u.c) := by
        have h : 0.28 ≤ x-u.c := by unfold c; linarith [u.bp.2,u.bl.1,u.bh.1,u.bg.2]
        unfold gain loss
        rw [min_eq_right (show 0 ≤ x-u.c by linarith),
          min_eq_left (show 2*u.h-(x-u.c) ≤ 0 by linarith [u.bh.2])]
        have z0 : 0.15*0.36 ≤ (x-u.c-2*u.h)*(4*u.h+2*u.j) := by
          exact mul_le_mul (by linarith [u.bh.2]) (by unfold j; linarith [u.bl.2])
            (by norm_num) (by linarith [u.bh.2])
        linarith only [z0]
      have hk : 0.126*0.18 ≤ 2*u.h*(2*u.h+u.j) := by
        have := u.bh.1
        exact mul_le_mul (by linarith) (by unfold j; linarith [u.bl.2]) (by norm_num) (by linarith)
      have hf := pow_le_pow_left₀ (show 0 ≤ 1-u.l by linarith [u.bl.2])
        (show 1-u.l ≤ 0.225 by linarith [u.bl.1]) 2
      unfold rawQ
      linarith only [hc,hd,he,hk,hf,sq_nonneg (u.g-u.l)]
    linarith only [large,s,t,u.gain_ge (u.d-z),u.posQ (x+z-1),u.posQ (1+x-z),u.contact x z]
  unfold localTarget
  split
  · rename_i h
    have j : 0.050 ≤ u.j := by unfold j; linarith [u.bh.2,u.bl.2]
    have hp (y : ℝ) (ll : -u.j ≤ y-u.c) (rr : -u.j ≤ u.d-y) : u.lineP y ≤ u.priceP y := by
      unfold priceP
      apply le_trans _ (le_max_right _ _)
      have a := u.small_loss _ ll
      have b := u.small_loss _ rr
      unfold loss at a b
      linarith only [a,b]
    obtain ⟨h₁,h₂⟩ := h
    linarith only [hp x (by linarith) (by linarith),hp z (by linarith) (by linarith),
      u.linear_contact x z,u.line_le (x+z-1),u.posQ (1+x-z)]
  rename_i h
  by_cases hi : 1+x-z ≤ 2*u.l-u.g
  · apply gen
    linarith only [u.raw_le _ hi, u.gain_ge (x-u.c),u.gain_ge (u.d-z)]
  have a : u.l-u.g ≤ 1+x-z-u.l := by linarith only [hi]
  apply gen
  by_cases h₁ : u.c-0.050 ≤ x
  · have h₂ : ¬z ≤ u.d+0.050 := fun v => h ⟨h₁,v⟩
    have bound := u.absorbs (x-u.c) _ a
      (by unfold d at h₂; unfold c j; linarith)
      (by unfold d at h₂; unfold c; linarith [u.bl.1,u.bh.1,u.bg.2]) (by linarith)
    linarith only [bound,u.posQ (1+x-z),u.gain_ge (u.d-z)]
  have bound := u.absorbs (u.d-z) _ a
    (by unfold c at h₁; unfold d j; linarith)
    (by unfold c at h₁; unfold d; linarith [u.bl.1,u.bh.1,u.bg.2]) (by linarith)
  linarith only [bound,u.posQ (1+x-z),u.gain_ge (x-u.c)]

theorem cover (balanced : u.balanced) (x z : ℝ) (hxz : x ≤ z) (hz : z ≤ 1) :
    u.target ≤ u.priceP x + u.priceP z + u.priceQ (x+z-1) + u.priceQ (1+x-z) := by
  have q : u.targetQ = u.target := by
    unfold targetQ
    unfold Board.Profile.balanced at balanced
    linarith only [balanced]
  simpa only [localTarget,q,ite_self] using u.cover_two x z hxz hz

end
end Board.Profile
