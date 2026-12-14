import Optimum

/-! Two simultaneous supporting inequalities with the same choice of sector. -/
namespace Board.Profile
noncomputable section

variable {u : Profile} {r : Root}

def sep (u : Profile) := 1-2*u.h-u.g
def slope (u : Profile) := 2+u.g-3*u.p-2*u.h
def gamma (u : Profile) := 2*(1-u.p-2*u.h)

theorem Exact.identities (a : u.Exact r) :
    104-57*alpha r+17*u.gamma=8*(r.t+4) ∧
    108*alpha r+10*u.gamma-208=8*((r.t+4)^2-24) := by
  unfold alpha gamma
  rw [a.parameter,a.hp,a.hh]
  constructor <;> ring

theorem constants (u : Profile) :
    0.147 ≤ u.sep ∧ u.sep ≤ 0.15 ∧ 0 ≤ u.slope ∧ u.slope ≤ 2 ∧
    0 ≤ u.gamma ∧ u.gamma ≤ 2 := by
  unfold sep slope gamma
  obtain ⟨a,b⟩ := u.bp
  obtain ⟨c,d⟩ := u.bh
  obtain ⟨e,f⟩ := u.bg
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem Exact.target_upper (a : u.Exact r) : u.target ≤ 0.81 := by
  have A : u.c-u.p ≤ 0.332 := by unfold c; linarith [u.bp.1,u.bh.1]
  have B : 2*u.l-u.c-u.p ≤ 0.84 := by unfold c; linarith [a.narrow.2,u.bp.1,u.bh.2]
  have C : u.l-u.p ≤ 0.585 := by linarith [a.narrow.2,u.bp.1]
  have X := mul_le_mul A B (by unfold c; linarith [a.narrow.1,u.bp.2,u.bh.1]) (by norm_num)
  have Y := mul_le_mul u.bh.2 C (sub_nonneg.mpr u.pl.le) (by norm_num)
  have Z := pow_le_pow_left₀ (sub_nonneg.mpr u.pl.le) C 2
  have W := pow_le_pow_left₀ (show 0 ≤ u.h by linarith [u.bh.1]) u.bh.2 2
  unfold target lineQ rawQ base
  linarith only [X,Y,Z,W,sq_nonneg (u.g-u.l)]

variable (a : u.Exact r) (s : ℝ) (hs : |s| ≤ 1/50)

def Exact.tilt (a : u.Exact r) (s : ℝ) (hs : |s| ≤ 1/50) : Profile :=
  ⟨u.p,u.h,u.g,u.l+s,u.bp,u.bh,u.bg,by
    obtain ⟨l,h⟩ := abs_le.mp hs
    constructor <;> linarith [a.narrow.1,a.narrow.2]⟩

theorem Exact.level : (a.tilt s hs).target = u.target+s*u.slope := by
  unfold target lineQ rawQ base slope c
  simp only [tilt]
  ring

theorem Exact.other : (a.tilt s hs).targetQ = u.target+s*u.slope-s*u.sep := by
  have b := a.bal
  unfold balanced at b
  unfold targetQ
  rw [a.level]
  simp only [tilt,sep]
  linear_combination b/2

set_option maxHeartbeats 2500000 in
theorem Exact.bill :
    4*(prim (a.tilt s hs).priceP 1+prim (a.tilt s hs).priceQ 1) =
    alpha r*(u.target+s*u.slope)-s*u.sep*u.gamma := by
  have D : 2*u.g^2+4*u.g*u.h+4*u.g*u.p-4*u.g+4*u.h^2-4*u.h-3*u.p^2+2*u.p+1=0 := by
    have z := r.eq
    unfold poly at z
    rw [a.hp,a.hh,a.hg]
    linear_combination (-(20*r.t+48)/3609)*z
  rw [mul_add (alpha r),← a.mass,(a.tilt s hs).p_cost,(a.tilt s hs).q_cost,
    u.p_cost,u.q_cost]
  unfold areaQ q0 lineP lineQ rawQ base c d e f alpha slope sep gamma
  rw [a.parameter]
  simp only [tilt]
  linear_combination s*D

open scoped Classical in
def label (u : Profile) (x z : ℝ) : ℕ := if u.linearZone x z then 0 else 1

theorem Exact.both (x z : ℝ) (hxz : x ≤ z) (hz : z ≤ 1) :
    u.target+s*u.slope-s*u.sep*u.label x z ≤
    (a.tilt s hs).priceP x+(a.tilt s hs).priceP z+
    (a.tilt s hs).priceQ (x+z-1)+(a.tilt s hs).priceQ (1+x-z) := by
  apply le_trans _ ((a.tilt s hs).cover_two x z hxz hz)
  unfold localTarget label
  rw [show (a.tilt s hs).linearZone x z = u.linearZone x z from rfl,a.level,a.other]
  split <;> simp

end
end Board.Profile
