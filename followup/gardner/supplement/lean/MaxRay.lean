import MaxBox

namespace MCap
open Finset
variable {p n : ℕ}

def toward (n : ℕ) (x : ℤ) : ℤ := if 2*x < n then 1 else -1

lemma toward_sq (n : ℕ) (x : ℤ) : toward n x * toward n x = 1 := by
  unfold toward
  split <;> norm_num

lemma toward_ne (n : ℕ) (x : ℤ) : toward n x ≠ 0 := by
  unfold toward
  split <;> norm_num

lemma ray_band {p g i v : ℤ} (hp : 0 < p) (hg : 0 < g)
    (hi : 0 ≤ i) (hu : i ≤ p*g) (hv : p ≤ 2*(g*v)) (hb : g*v ≤ 3*p) :
    32*p^3 ≤ p*(64*p*g+i)*v ∧ p*(64*p*g+i)*v ≤ 195*p^3 := by
  have vp : 0 < v := pos_of_mul_pos_right (by omega : 0 < g*v) hg.le
  have l := mul_le_mul_of_nonneg_left hv (sq_nonneg p)
  have r := mul_le_mul_of_nonneg_left hb (sq_nonneg p)
  have t := mul_le_mul_of_nonneg_left hu (show 0 ≤ p*v by positivity)
  have e : 0 ≤ p*i*v := by positivity
  constructor <;> linarith only [l,r,t,e]

lemma margin_ray (f : Frame p n) {x w a u d o b g i : ℤ}
    (hx : 0 ≤ x ∧ x < n) (hw : |w| ≤ 8*(p:ℤ)^3)
    (hu : 0 ≤ u ∧ u < p) (hd : |d| ≤ 3*(p:ℤ))
    (hg : 0 < g) (hi : 0 ≤ i ∧ i ≤ p*g) (hb : g*b = d)
    (h1 : (p:ℤ) ≤ 2*(toward n x * o * d)) (h2 : toward n x * o * d ≤ 3*(p:ℤ))
    (ha : (p:ℤ)*a = x-w+u*d+o*(64*(p:ℤ)*g+i)*p*b) : margin p n a := by
  have hp : (0:ℤ) < p := by exact_mod_cast f.pos
  have hl : 1000*(p:ℤ)^3 ≤ n := by exact_mod_cast f.lo
  have vp : g * (toward n x * o * b) = toward n x * o * d := by rw [←hb]; ring
  rw [←vp] at h1 h2
  have band := ray_band hp hg hi.1 hi.2 h1 h2
  have small : |u*d| ≤ 3*(p:ℤ)^3 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    have h := mul_le_mul hu.2.le hd (abs_nonneg _) hp.le
    linarith only [h,pow_le_pow_right₀ (by omega : 1 ≤ (p:ℤ)) (by decide : 2 ≤ 3)]
  rw [abs_le] at hw small
  have e : 0 < (p:ℤ)^3 := by positivity
  unfold margin
  unfold toward at band
  split at band <;> constructor <;> linarith

lemma int_sol {w : ℤ} (h : (w : ZMod p) = 0) : ∃ x : ℤ, (p:ℤ)*x = w := by
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp h
  exact ⟨x,hx.symm⟩

/-- A compatible direction yields p times its common divisor many translations. -/
theorem many_shifts (f : Frame p n) {z W : Pt} {q s g : ℤ}
    (hz : z ∈ board n)
    (hw : |W.1| ≤ 8*(p:ℤ)^3 ∧ |W.2| ≤ 8*(p:ℤ)^3)
    (hq : (p:ℤ) ≤ 2*q ∧ q < p)
    (hs : (p:ℤ) ≤ 2*(toward n z.2 * toward n z.1 * s) ∧
      toward n z.2 * toward n z.1 * s ≤ 3*(p:ℤ))
    (hs' : |s| ≤ 3*(p:ℤ))
    (hg : 0 < g) (gq : g ∣ q) (gs : g ∣ s)
    (hu : ∃ u : ℤ, 0 ≤ u ∧ u < p ∧ ((z.1-W.1+u*q:ℤ) : ZMod p) = 0 ∧
      ((z.2-W.2+u*s:ℤ) : ZMod p) = 0) :
    p*g.toNat ≤ ((box p n).filter fun A =>
      cross (q,s) (z-(W+zoom p A)) = 0).card := by
  obtain ⟨u,ul,uu,hx,hy⟩ := hu
  obtain ⟨x,ex⟩ := int_sol hx
  obtain ⟨y,ey⟩ := int_sol hy
  obtain ⟨a,ha⟩ := gq
  obtain ⟨b,hb⟩ := gs
  let o := toward n z.1
  let L (i : ℕ) := o*(64*(p:ℤ)*g+i)
  let shift (i : ℕ) : Pt := (x+L i*a,y+L i*b)
  obtain ⟨zx,zy⟩ := mem_board.mp hz
  have hp : (0:ℤ) < p := by exact_mod_cast f.pos
  have aq : a ≠ 0 := by intro he; rw [he,mul_zero] at ha; omega
  rw [←card_range (p*g.toNat)]
  apply card_le_card_of_injOn shift
  · intro i hi
    have hi' : (i:ℤ) < (p:ℤ)*g := by
      have h' : (i:ℤ) < (p:ℤ)*(g.toNat:ℤ) := by exact_mod_cast mem_range.mp hi
      rwa [Int.toNat_of_nonneg hg.le] at h'
    have ir : 0 ≤ (i:ℤ) ∧ (i:ℤ) ≤ (p:ℤ)*g := ⟨by positivity,hi'.le⟩
    have hX : (p:ℤ)*(shift i).1 = z.1-W.1+u*q+o*(64*(p:ℤ)*g+i)*p*a := by
      dsimp only [shift,L]; rw [mul_add,ex]; ring
    have hY : (p:ℤ)*(shift i).2 = z.2-W.2+u*s+o*(64*(p:ℤ)*g+i)*p*b := by
      dsimp only [shift,L]; rw [mul_add,ey]; ring
    refine mem_filter.mpr ⟨(box_mem f).mpr ⟨?_,?_⟩,?_⟩
    · exact margin_ray f zx hw.1 ⟨ul,uu⟩ (by rw [abs_le]; omega)
        hg ir ha.symm (by unfold o; rw [toward_sq,one_mul]; omega)
        (by unfold o; rw [toward_sq,one_mul]; omega) hX
    · exact margin_ray f zy hw.2 ⟨ul,uu⟩ hs' hg ir hb.symm hs.1 hs.2 hY
    · simp only [cross,zoom,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
      rw [hX,hY,ha,hb]
      ring
  · intro i _ j _ e
    have e1 : x + L i*a = x + L j*a := congrArg Prod.fst e
    have e2 := mul_right_cancel₀ aq (add_left_cancel e1)
    have e3 := mul_left_cancel₀ (toward_ne n z.1) e2
    exact_mod_cast add_left_cancel e3

end MCap
