import Cover

open intervalIntegral
namespace Board.Profile
noncomputable section

def areaQ (a b k x y : ℝ) :=
  (y-x)*(a*(x^2+x*y+y^2)/3+b*(x+y)/2+k)

theorem part {F : ℝ → ℝ} (hf : Continuous F) {x y : ℝ} (h : x ≤ y)
    (a b k : ℝ) (eq : ∀ t ∈ Set.Icc x y, F t = a*t^2+b*t+k) :
    prim F y - prim F x = areaQ a b k x y := by
  rw [← primitive hf]
  unfold span areaQ
  have he : (∫ t in x..y, F t) = ∫ t in x..y, a*t^2+b*t+k := by
    apply integral_congr
    rw [Set.uIcc_of_le h]
    exact eq
  rw [he, integral_add ((show Continuous (fun t : ℝ => a*t^2+b*t) by fun_prop).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)]
  rw [integral_add ((show Continuous (fun t : ℝ => a*t^2) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => b*t) by fun_prop).intervalIntegrable _ _),
    integral_const_mul,integral_const_mul,integral_const,integral_pow,integral_id,smul_eq_mul]
  norm_num
  ring

variable (u : Profile)

theorem p_cost : prim u.priceP 1 =
    areaQ (-1) (2*u.l) (-u.p*(2*u.l-u.p)) u.p u.c +
    areaQ 0 (u.l-u.p) (u.base-(u.l-u.p)*u.c) u.c u.d +
    areaQ (-1) 2 (u.lineP u.d-u.d*(2-u.d)) u.d 1 := by
  have hp : 0 ≤ u.p := by linarith [u.bp.1]
  have hc : u.p ≤ u.c := by unfold c; linarith [u.bp.2,u.bh.2]
  have hd : u.d ≤ 1 := by unfold d; linarith [u.bp.2,u.bh.2]
  have h₀ := part u.contP hp 0 0 0 (by
    intro t ht
    rw [left _ _ (ht.2.trans hc),lp,max_eq_left
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) (by linarith [ht.2,u.pl]))]
    ring)
  have h₁ := part u.contP hc (-1) (2*u.l) (-u.p*(2*u.l-u.p)) (by
    intro t ht
    have : u.c < u.l := by unfold c; linarith [u.bp.2,u.bh.1,u.bl.1]
    rw [left _ _ ht.2,lp,max_eq_right
      (mul_nonneg (sub_nonneg.mpr ht.1) (by linarith [ht.2,u.pl]))]
    ring)
  have h₂ := part u.contP u.cd 0 (u.l-u.p) (u.base-(u.l-u.p)*u.c) (by
    intro t ht
    rw [middleP _ _ ht.1 ht.2]
    unfold lineP
    ring)
  have h₃ := part u.contP hd (-1) 2 (u.lineP u.d-u.d*(2-u.d)) (by
    intro t ht
    have h : 0 ≤ u.lineP u.d := (u.middleP u.d u.cd le_rfl) ▸ u.posP u.d
    rw [right _ _ ht.1,rp,max_eq_right
      (add_nonneg h (mul_nonneg (sub_nonneg.mpr ht.1) (by linarith [ht.2])))]
    ring)
  have z : prim u.priceP 0 = 0 := by simp [prim]
  unfold areaQ at *
  linarith only [h₀,h₁,h₂,h₃,z]

def q0 := (u.l^2-(u.g-u.l)^2)/2

theorem q_out (x : ℝ) (hg : x ≤ u.g) (hx : x ≤ u.e ∨ u.f ≤ x) :
    u.priceQ x = u.rawQ x := by
  have a : 0 ≤ u.rawQ x := by
    rw [rq]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith [u.bl.1,u.bg.2])) (by norm_num)
  have b : u.lineQ x ≤ u.rawQ x := by
    have q := u.chord x
    have r : u.e ≤ u.f := by unfold e f; linarith [u.bh.1]
    rcases hx with l|l
    · linarith only [q,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l)
        (sub_nonneg.mpr (l.trans r))]
    · linarith only [q,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (r.trans l))
        (sub_nonpos.mpr l)]
  unfold priceQ
  rw [min_eq_left (show x ≤ u.l by linarith [u.bg.2,u.bl.1]), max_eq_right (max_le a b)]

theorem q_cost : prim u.priceQ 1 =
    areaQ (1/2) (-u.l) u.q0 0 u.e +
    areaQ 0 (u.p-u.l) (u.lineQ 0) u.e u.f +
    areaQ (1/2) (-u.l) u.q0 u.f u.g := by
  have he : 0 ≤ u.e := by unfold e; linarith [u.bp.1,u.bh.2]
  have hf : u.e ≤ u.f := by unfold e f; linarith [u.bh.1]
  have hg : u.f ≤ u.g := by unfold f; linarith [u.bp.2,u.bh.2,u.bg.1]
  have hl : u.g ≤ u.l := by linarith [u.bg.2,u.bl.1]
  have h₀ := part u.contQ he (1/2) (-u.l) u.q0 (by
    intro t ht
    rw [q_out _ _ (ht.2.trans (hf.trans hg)) (.inl ht.2)]
    unfold rawQ q0
    ring)
  have h₁ := part u.contQ hf 0 (u.p-u.l) (u.lineQ 0) (by
    intro t ht
    have a : 0 ≤ u.rawQ t := by
      rw [rq]
      exact div_nonneg (mul_nonneg (by linarith [ht.2]) (by linarith [ht.2])) (by norm_num)
    have b : u.rawQ t ≤ u.lineQ t := by
      linarith only [u.chord t,mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
    unfold priceQ
    rw [min_eq_left (ht.2.trans (hg.trans hl)),max_eq_right (a.trans b),max_eq_left b]
    unfold lineQ
    ring)
  have h₂ := part u.contQ hg (1/2) (-u.l) u.q0 (by
    intro t ht
    rw [q_out _ _ ht.2 (.inr ht.1)]
    unfold rawQ q0
    ring)
  have h₃ := part u.contQ (show u.g ≤ 1 by linarith [u.bg.2]) 0 0 0 (by
    intro t ht
    have a : u.rawQ (min t u.l) ≤ 0 := by
      rw [rq]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_min ht.1 hl)) (by linarith [min_le_right t u.l])) (by norm_num)
    have b : u.lineQ t ≤ 0 := by
      have b' := u.line_le u.g
      rw [u.q_out u.g le_rfl (.inr hg),rq,sub_self,zero_mul,zero_div] at b'
      unfold lineQ at b' ⊢
      linarith only [b',mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u.pl.le) (sub_nonneg.mpr ht.1)]
    unfold priceQ
    rw [max_eq_left b,max_eq_left a]
    ring)
  have z : prim u.priceQ 0 = 0 := by simp [prim]
  unfold areaQ at *
  linarith only [h₀,h₁,h₂,h₃,z]

end
end Board.Profile
