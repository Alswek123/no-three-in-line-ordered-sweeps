import GridUpper
import Separation

/-! The four-direction fractional packing problem on each checkerboard colour,
including the finite inequalities and the limit for arbitrary sequences of colours. -/
open Set Filter Topology
namespace Board.Grid
noncomputable section

theorem packing_compact (n : ℕ) (e : ℤ) : IsCompact {w : Site n e → ℝ | Pack w} := by
  have eq : {w : Site n e → ℝ | Pack w} =
      Icc (0 : Site n e → ℝ) (fun _ => 2) ∩ projection n e ⁻¹' Iic limitLoads := by
    ext w
    constructor
    · rintro ⟨nn,cap⟩
      refine ⟨⟨nn,fun p => ?_⟩,?_⟩
      · have charge := cap 0 (level e 0 p)
        have h : w p ≤ load w 0 (level e 0 p) := by
          unfold load
          apply le_trans _ (Finset.single_le_sum (a:=p) _ (Finset.mem_univ p))
          · simp
          intro i _
          split <;> simp [nn]
        exact h.trans charge
      · intro r k
        change projection n e w r k ≤ 2
        rw [eval_proj]
        exact cap r k
    · rintro ⟨⟨nn,_⟩,cap⟩
      refine ⟨nn,fun r k => ?_⟩
      rw [← eval_proj]
      exact cap r k
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_Iic.preimage (proj_cont n e))

theorem maximum (n : ℕ) (e : ℤ) : IsGreatest (values n e) (optimum n e) := by
  have c : IsCompact (values n e) :=
    (packing_compact n e).image
      (continuous_finset_sum Finset.univ fun (q : Site n e) _ => continuous_apply q)
  refine c.isGreatest_sSup ⟨0,fun _ => 0,⟨fun _ => le_rfl,?_⟩,by simp⟩
  intro r k
  simp [load]

theorem finite_bounds (r : Root) (n : ℕ) (hn : 4 ≤ n) (e : ℤ) :
    ((n:ℝ)-3)*alpha r ≤ optimum n e ∧ optimum n e ≤ ((n:ℝ)+1)*alpha r := by
  have lhs : 0 < ((n:ℝ)-3)*alpha r := by
    have a : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by linarith) (by linarith [(alpha_range r).1])
  have mass : ((n:ℝ)-3)*alpha r ∈ values n e :=
    (finite_duality lhs).mpr fun _ h => lower_bill r hn h
  refine ⟨(maximum n e).2 mass,?_⟩
  obtain ⟨p,hp,hcost⟩ := upper_bill r n e
  obtain ⟨w,hw,h⟩ := (maximum n e).1
  rw [← h]
  exact (weak_dual hp hw).trans hcost

theorem ratio (r : Root) (colour : ℕ → ℤ) :
    Tendsto (fun n : ℕ => optimum n (colour n)/n) atTop (𝓝 (alpha r)) := by
  have a (c : ℝ) : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo := (tendsto_const_nhds (x:=alpha r)).sub (a (3*alpha r))
  have hi := (tendsto_const_nhds (x:=alpha r)).add (a (alpha r))
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply lo.squeeze' hi
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith only [(finite_bounds r n hn (colour n)).1]
  filter_upwards [eventually_ge_atTop 4] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  linarith only [(finite_bounds r n hn (colour n)).2]

theorem middle_unique (r : Root) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) (eq : cubic x = 0) :
    x = alpha r := by
  obtain ⟨a,b⟩ := alpha_range r
  have neg : 401*(x^2+x*alpha r+(alpha r)^2)-1744*(x+alpha r)+2240 < 0 := by
    have l : 1.57 ≤ alpha r := by linarith
    have u : alpha r ≤ 1.58 := by linarith
    linarith [hx.1,hx.2,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
      mul_le_mul_of_nonneg_left u (by linarith [hx.1] : 0 ≤ x),
      pow_le_pow_left₀ (by linarith : 0 ≤ alpha r) u 2]
  have h : (x-alpha r)*(401*(x^2+x*alpha r+(alpha r)^2)-1744*(x+alpha r)+2240) = 0 := by
    have e := alpha_cubic r
    unfold cubic at eq e
    linear_combination eq - e
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right neg.ne)

/-- Prellberg, arXiv:2605.09215v2, Conjecture 1. The bound is uniform
in the colour and gives the limit even when the colour changes with n. -/
theorem prellberg_one :
    ∃ z : ℝ, 401*z^3-1744*z^2+2240*z-768=0 ∧
      1.5768233968738 < z ∧ z < 1.5768233968739 ∧
      (∀ x ∈ Icc (1:ℝ) 2, 401*x^3-1744*x^2+2240*x-768=0 → x=z) ∧
      (∀ n : ℕ, 4 ≤ n → ∀ e : ℤ,
        IsGreatest (values n e) (optimum n e) ∧
        ((n:ℝ)-3)*z ≤ optimum n e ∧ optimum n e ≤ ((n:ℝ)+1)*z) ∧
      (∀ colour : ℕ → ℤ, Tendsto (fun n : ℕ => optimum n (colour n)/n) atTop (𝓝 z)) := by
  obtain ⟨r⟩ := rootExists
  exact ⟨alpha r,alpha_cubic r,(alpha_range r).1,(alpha_range r).2,
    fun _ => middle_unique r,fun n hn e => ⟨maximum n e,finite_bounds r n hn e⟩,ratio r⟩

#print axioms Board.Grid.prellberg_one
end
end Board.Grid
