import MovingQ

/-! Exact first variation of the integral bill. -/
open intervalIntegral
namespace Board.Profile
noncomputable section
variable (u : Profile) {r : Root}

theorem contStarP : Continuous u.starP := by unfold starP distP; fun_prop
theorem contStarQ : Continuous u.starQ := by unfold starQ; fun_prop
theorem contMoveP (s : ℝ) : Continuous (u.moveP s) :=
  u.contP.add (continuous_const.mul u.contStarP)
theorem contMoveQ (s : ℝ) : Continuous (u.moveQ s) :=
  u.contQ.add (continuous_const.mul u.contStarQ)

theorem first_P : 4*prim u.starP 1 = 3*(1-u.p)^2-4*u.h^2 := by
  have h₀ := part u.contStarP (show 0 ≤ u.p by linarith [u.bp.1]) 0 0 0 (by
    intro t ht
    rw [starP,u.dist_before (ht.2.trans u.pc),max_eq_left (sub_nonneg.mpr ht.2)]
    ring)
  have h₁ := part u.contStarP u.pc 0 2 (-2*u.p) (by
    intro t ht
    rw [starP,u.dist_before ht.2,max_eq_right (sub_nonpos.mpr ht.1)]
    ring)
  have h₂ := part u.contStarP u.cd 0 1 (u.c-2*u.p) (by
    intro t ht
    rw [starP,u.dist_within ht.1 ht.2,max_eq_right (sub_nonpos.mpr (u.pc.trans ht.1))]
    ring)
  have h₃ := part u.contStarP (show u.d ≤ 1 by linarith [u.bounds_cd.2.2.2]) 0 0 (1-u.p) (by
    intro t ht
    rw [starP,u.dist_after ht.1,max_eq_right (sub_nonpos.mpr (u.pc.trans (u.cd.trans ht.1)))]
    unfold c d
    ring)
  have z : prim u.starP 0 = 0 := by simp [prim]
  unfold areaQ at h₀ h₁ h₂ h₃
  unfold c at h₁ h₂
  unfold d at h₂ h₃
  linarith only [h₀,h₁,h₂,h₃,z]

theorem first_Q : 4*prim u.starQ 1 = 2*u.g^2 := by
  have h₀ := part u.contStarQ (show 0 ≤ u.g by linarith [u.bg.1]) 0 (-1) u.g (by
    intro t ht
    rw [starQ,max_eq_left (sub_nonneg.mpr ht.2)]
    ring)
  have h₁ := part u.contStarQ (show u.g ≤ 1 by linarith [u.bg.2]) 0 0 0 (by
    intro t ht
    rw [starQ,max_eq_right (sub_nonpos.mpr ht.1)]
    ring)
  have z : prim u.starQ 0 = 0 := by simp [prim]
  unfold areaQ at h₀ h₁
  linarith only [h₀,h₁,z]

theorem first_bill (a : u.Exact r) :
    4*(prim u.starP 1+prim u.starQ 1)=alpha r*u.slope-u.sep*u.gamma := by
  have D : 2*u.g^2+4*u.g*u.h+4*u.g*u.p-4*u.g+4*u.h^2-4*u.h-3*u.p^2+2*u.p+1=0 := by
    have z := r.eq
    unfold poly at z
    rw [a.hp,a.hh,a.hg]
    linear_combination (-(20*r.t+48)/3609)*z
  unfold alpha slope sep gamma
  rw [a.parameter]
  linarith only [D,u.first_P,u.first_Q]

theorem prim_move {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q) (s : ℝ) :
    prim (fun x => P x+s*Q x) 1 = prim P 1+s*prim Q 1 := by
  unfold prim
  rw [integral_add (hp.intervalIntegrable _ _)
    ((continuous_const.mul hq).intervalIntegrable _ _),integral_const_mul]

theorem moved_cost (a : u.Exact r) (s : ℝ) :
    4*(prim (u.moveP s) 1+prim (u.moveQ s) 1) =
    alpha r*u.target + s*(alpha r*u.slope-u.sep*u.gamma) := by
  rw [← u.first_bill a,← a.mass]
  unfold moveP moveQ
  rw [prim_move u.contP u.contStarP,prim_move u.contQ u.contStarQ]
  ring

end
end Board.Profile
