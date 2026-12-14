import Dictionary

/-! The three limiting ratios with the original, unscaled grid constraints. -/
open Board Board.Grid Set Filter Topology
namespace Prellberg
noncomputable section

theorem root_order (r : Root) : middleRoot (alpha r) := by
  let z := alpha r
  have h : polynomial z = 0 := alpha_cubic r
  have hc : Continuous polynomial := by unfold polynomial; fun_prop
  obtain ⟨a,ha,pa⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Icc (polynomial 0) (polynomial 1) by norm_num [polynomial])
  obtain ⟨b,hb,pb⟩ := intermediate_value_Icc (show (2:ℝ) ≤ 3 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Icc (polynomial 2) (polynomial 3) by norm_num [polynomial])
  have az : a < z := by unfold z; linarith [ha.2,(alpha_range r).1]
  have zb : z < b := by unfold z; linarith [hb.1,(alpha_range r).2]
  let Q := fun t : ℝ => 401*(t^2+t*a+a^2)-1744*(t+a)+2240
  have one (t : ℝ) : polynomial t = (t-a)*Q t := by
    unfold polynomial at pa ⊢
    unfold Q
    linear_combination pa
  have qz : Q z = 0 :=
    (mul_eq_zero.mp ((one z).symm.trans h)).resolve_left (sub_ne_zero.mpr az.ne')
  have qb : Q b = 0 :=
    (mul_eq_zero.mp ((one b).symm.trans pb)).resolve_left (sub_ne_zero.mpr (az.trans zb).ne')
  have two (t : ℝ) : Q t = (t-z)*(401*(t+z+a)-1744) := by
    unfold Q at qz ⊢
    linear_combination qz
  have last : 401*(b+z+a)-1744 = 0 :=
    (mul_eq_zero.mp ((two b).symm.trans qb)).resolve_left (sub_ne_zero.mpr zb.ne')
  refine ⟨h,a,b,az,zb,fun t => ?_⟩
  rw [one,two,show 401*(t+z+a)-1744 = 401*(t-b) by linarith only [last]]
  change _ ↔ t = a ∨ t = z ∨ t = b
  norm_num [mul_eq_zero,sub_eq_zero]

theorem finite_result (r : Root) (n : ℕ) (hn : 4 ≤ n) {e : ℤ} (he : e=0 ∨ e=1) :
    IsGreatest (attainable n e) (Lmono n e) ∧
    ((n:ℝ)-3)*alpha r ≤ Lmono n e ∧ Lmono n e ≤ ((n:ℝ)+1)*alpha r := by
  rw [values_eq n he,lp_eq n he]
  exact ⟨maximum n e,finite_bounds r n hn e⟩

theorem sequence_limit (r : Root) (size : ℕ → ℕ) (hs : Tendsto size atTop atTop)
    (colour : ℕ → ℤ) (he : ∀ m, colour m = 0 ∨ colour m = 1) :
    Tendsto (fun m => Lmono (size m) (colour m) / (size m:ℝ)) atTop (𝓝 (alpha r)) := by
  have lo := (tendsto_const_nhds (x:=alpha r)).sub
    ((tendsto_const_nhds (x:=3*alpha r)).div_atTop (tendsto_natCast_atTop_atTop.comp hs))
  have hi := (tendsto_const_nhds (x:=alpha r)).add
    ((tendsto_const_nhds (x:=alpha r)).div_atTop (tendsto_natCast_atTop_atTop.comp hs))
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply lo.squeeze' hi
  · filter_upwards [hs.eventually (eventually_ge_atTop 4)] with m hm
    have pos : 0 < (size m:ℝ) := by exact_mod_cast (show 0 < size m by omega)
    simp only [Function.comp_apply]
    rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith only [(finite_result r _ hm (he m)).2.1]
  filter_upwards [hs.eventually (eventually_ge_atTop 4)] with m hm
  have pos : 0 < (size m:ℝ) := by exact_mod_cast (show 0 < size m by omega)
  simp only [Function.comp_apply]
  rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  linarith only [(finite_result r _ hm (he m)).2.2]

/-- Prellberg, No-three-in-line sets on the checkerboard grid,
arXiv:2605.09215v2, Conjecture 1. -/
theorem conjecture_one : conjectureOne := by
  obtain ⟨r⟩ := rootExists
  have even : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro m; unfold id; omega) tendsto_id
  have odd : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (by intro m; omega) even
  exact ⟨alpha r,root_order r,
    sequence_limit r _ odd (fun _ => 0) (fun _ => .inl rfl),
    sequence_limit r _ odd (fun _ => 1) (fun _ => .inr rfl),
    fun e he => sequence_limit r _ even (fun _ => e) (fun _ => he)⟩

/-- Uniform finite certificate, in the same unscaled formulation. -/
theorem uniform_bound :
    ∃ z : ℝ, middleRoot z ∧ 1.5768233968738 < z ∧ z < 1.5768233968739 ∧
      ∀ n : ℕ, 4 ≤ n → ∀ e : ℤ, (e=0 ∨ e=1) →
        IsGreatest (attainable n e) (Lmono n e) ∧
        ((n:ℝ)-3)*z ≤ Lmono n e ∧ Lmono n e ≤ ((n:ℝ)+1)*z := by
  obtain ⟨r⟩ := rootExists
  exact ⟨alpha r,root_order r,(alpha_range r).1,(alpha_range r).2,
    fun n hn _ he => finite_result r n hn he⟩

#print axioms Prellberg.conjecture_one
#print axioms Prellberg.uniform_bound

end
end Prellberg
