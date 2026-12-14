import Costs
open intervalIntegral
namespace Board
noncomputable section

def expense (P Q : ℝ → ℝ) := 4*(prim P 1 + prim Q 1)

def Admissible (P Q : ℝ → ℝ) : Prop :=
  Continuous P ∧ Continuous Q ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ P t) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ Q t) ∧ Covers P Q

structure Profile.Exact (u : Profile) (r : Root) : Prop where
  bal : u.balanced
  hp : u.p = (411-252*r.t-34*r.t^2)/1203
  hh : u.h = (342-438*r.t-40*r.t^2)/1203
  hg : u.g = (450+690*r.t+74*r.t^2)/1203
  hl : u.l = (26976+28050*r.t+2677*r.t^2)/55338
  narrow : 0.795 ≤ u.l ∧ u.l ≤ 0.796

theorem profileExists (r : Root) : ∃ u : Profile, u.Exact r := by
  have a := r.lo
  have b := r.hi
  norm_num [B,H,L] at a b
  have lo : 0.57609 ≤ r.t := by linarith
  have hi : r.t ≤ 0.57610 := by linarith
  have lo' := pow_le_pow_left₀ (by norm_num) lo 2
  have hi' := pow_le_pow_left₀ (by linarith : 0 ≤ r.t) hi 2
  have h := r.eq
  unfold poly at h
  refine ⟨⟨(411-252*r.t-34*r.t^2)/1203, (342-438*r.t-40*r.t^2)/1203,
    (450+690*r.t+74*r.t^2)/1203, (26976+28050*r.t+2677*r.t^2)/55338,
    ?_,?_,?_,?_⟩,?_,rfl,rfl,rfl,rfl,?_⟩
  · constructor <;> linarith only [lo,hi,lo',hi']
  · constructor <;> linarith only [lo,hi,lo',hi']
  · constructor <;> linarith only [lo,hi,lo',hi']
  · constructor <;> linarith only [lo,hi,lo',hi']
  · simp only [Profile.balanced]
    linear_combination (-2*(5*r.t-69)/83007)*h

  · constructor <;> linarith only [lo,hi,lo',hi']

theorem Profile.Exact.parameter {u : Profile} {r : Root} (a : u.Exact r) : Board.p r = u.p := by
  have z := r.eq
  unfold poly at z
  unfold Board.p m
  rw [a.hp,mul_one_div,div_eq_iff (denom_pos r).ne']
  unfold A gap
  linear_combination ((17*r.t+279)/10827)*z

set_option maxHeartbeats 2500000 in
theorem Profile.Exact.mass {u : Profile} {r : Root} (a : u.Exact r) :
    4*(prim u.priceP 1+prim u.priceQ 1) = alpha r * u.target := by
  have z := r.eq
  unfold poly at z
  rw [u.p_cost,u.q_cost]
  unfold Profile.areaQ Profile.q0 Profile.target Profile.lineP Profile.lineQ
    Profile.rawQ Profile.base Profile.c Profile.d Profile.e Profile.f alpha
  rw [a.parameter,a.hp,a.hh,a.hg,a.hl]
  linear_combination (-2*(12299*r.t^3+157452*r.t^2+410886*r.t+151902)/99857421)*z

theorem profile_attain (r : Root) : ∃ u : Profile, u.Exact r ∧
    Admissible (fun t => u.priceP t/u.target) (fun t => u.priceQ t/u.target) ∧
    expense (fun t => u.priceP t/u.target) (fun t => u.priceQ t/u.target) = alpha r := by
  obtain ⟨u,a⟩ := profileExists r
  have mass := a.mass
  refine ⟨u, a, ?_, ?_⟩
  · refine ⟨u.contP.div_const _,u.contQ.div_const _,fun t _ => div_nonneg (u.posP t)
      u.posTarget.le,fun t _ => div_nonneg (u.posQ t) u.posTarget.le,?_⟩
    intro x y xy hy _
    rw [← add_div,← add_div,← add_div, le_div_iff₀ u.posTarget,one_mul]
    exact u.cover a.bal x y xy hy
  · unfold expense prim
    rw [integral_div,integral_div,← add_div, ← mul_div_assoc, div_eq_iff u.posTarget.ne']
    exact mass

theorem attain (r : Root) : ∃ P Q : ℝ → ℝ, Admissible P Q ∧ expense P Q = alpha r := by
  obtain ⟨u,_,a,b⟩ := profile_attain r
  exact ⟨_,_,a,b⟩

/-- The continuous two-price minimum is attained and is the specified cubic root. -/
theorem continuous_optimum :
    ∃ z : ℝ, 401*z^3-1744*z^2+2240*z-768=0 ∧
      1.5768233968738 < z ∧ z < 1.5768233968739 ∧
      IsLeast {v : ℝ | ∃ P Q : ℝ → ℝ, Admissible P Q ∧ expense P Q = v} z := by
  obtain ⟨r⟩ := rootExists
  refine ⟨alpha r,alpha_cubic r,(alpha_range r).1,(alpha_range r).2,attain r,?_⟩
  rintro _ ⟨P,Q,⟨hp,hq,pp,pq,hc⟩,rfl⟩
  exact sharp_lower r hp hq pp pq hc

#print axioms Board.continuous_optimum

end
end Board
