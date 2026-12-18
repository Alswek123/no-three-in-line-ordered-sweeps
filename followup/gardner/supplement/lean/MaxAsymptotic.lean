import MaxParams
import Mathlib.Analysis.SpecificLimits.Normed

namespace MCap
open Filter

lemma log_board {r p n : ℕ} (hr : 1 ≤ r) (f : Frame p n) (hu : p < budget (r+1)) :
    Real.log n ≤ 65000*(r:ℝ)^2 := by
  have hp := f.pos
  have hn := f.npos
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hi : (p:ℝ) ≤ ((2:ℝ)^((r+1)^2))^8 := by exact_mod_cast hu.le
  have lp := Real.log_le_log (by positivity) hi
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at lp
  have e : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have b : Real.log p ≤ 8*((r:ℝ)+1)^2 := by
    exact lp.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) e)
      (by norm_num))
  have h : (n:ℝ) ≤ 64000*(p:ℝ)^3 := by exact_mod_cast f.hi
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]
  have g := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64000)
  nlinarith only [rr,b,g]

lemma growth (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, toll k * (65000*(r:ℝ)^2) < (3/2:ℝ)^r := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 3/2)
  have pos : 0 < toll k * 65000 + 1 := by unfold toll; positivity
  filter_upwards [h.eventually (gt_mem_nhds (one_div_pos.mpr pos))] with r e
  have a : (r:ℝ)^2*(toll k*65000+1) < 1*(3/2:ℝ)^r :=
    (div_lt_div_iff₀ (by positivity) pos).mp e
  linarith only [a,sq_nonneg (r:ℝ)]

theorem eventually_small (k : ℕ) (hk : 100 ≤ k) :
    ∀ᶠ n : ℕ in atTop, k * minimum n ≤ 202*n := by
  obtain ⟨s,hs⟩ := eventually_atTop.1
    (((growth k).and (eventually_ge_atTop 1)).and (eventually_ge_atTop (start k)))
  have sb : 1 ≤ budget s := by unfold budget; exact Nat.succ_le_of_lt (by positivity)
  filter_upwards [eventually_ge_atTop (8000*(budget s)^3)] with n hn
  obtain ⟨p,hp,sp,f⟩ := prime_frame sb hn
  obtain ⟨r,sr,pr,rp⟩ := last_fit budget budget_ge sp
  obtain ⟨⟨large,hr⟩,st⟩ := hs r sr
  obtain ⟨D,lo,hi,rich,_⟩ := scales r
  obtain ⟨a,b⟩ := fit_scale st hi pr
  obtain ⟨q,m,h,km,pk,div,dm,big⟩ :=
    choose_parameters hp hk (lt_of_lt_of_le (by positivity) lo) a b
  apply finite_bound h f km pk div dm big
  exact (mul_le_mul_of_nonneg_left (log_board hr f rp) (by unfold toll; positivity : 0 ≤ toll k)).trans_lt
    (large.trans_le rich)

end MCap
