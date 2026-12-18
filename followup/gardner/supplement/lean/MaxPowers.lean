import MaxRate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MCap
open Filter Asymptotics

lemma beats_log_power (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ s : ℕ in atTop, 202*(500*(s:ℝ)^2)^d ≤ c * ((2^s:ℕ):ℝ) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2*d) (by norm_num : (1:ℝ)<2)
  have pos : (0:ℝ) < 202*500^d := by positivity
  filter_upwards [h.eventually (gt_mem_nhds (div_pos hc pos))] with s e
  have a : (s:ℝ)^(2*d)*(202*500^d) < c*(2:ℝ)^s :=
    (div_lt_div_iff₀ (by positivity) pos).mp e
  rw [mul_pow,← pow_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [a]

lemma compare_power {n s d : ℕ} {A c : ℝ} (ad : A ≤ d)
    (hl : 1 ≤ Real.log n) (hu : Real.log n ≤ 500*s*Real.log s)
    (hs : 0 < s) (hi : 2^s * minimum n ≤ 202*n)
    (small : 202*(500*(s:ℝ)^2)^d ≤ c * ((2^s:ℕ):ℝ)) :
    ‖(minimum n:ℝ)‖ ≤ c * ‖(n:ℝ)/(Real.log n)^A‖ := by
  have hlog : 0 < Real.log n := lt_of_lt_of_le zero_lt_one hl
  have hp := Real.rpow_pos_of_pos hlog A
  have a : Real.log n ≤ 500*(s:ℝ)^2 := by
    have b := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hs)
    nlinarith only [hu,b,Nat.cast_nonneg (α:=ℝ) s]
  have b : (Real.log n)^A ≤ (500*(s:ℝ)^2)^d := by
    apply (Real.rpow_le_rpow_of_exponent_le hl ad).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ hlog.le a d
  have g : ((2^s:ℕ):ℝ) * (minimum n:ℝ) ≤ 202*(n:ℝ) := by exact_mod_cast hi
  rw [Real.norm_natCast,Real.norm_of_nonneg (by positivity),← mul_div_assoc,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2^s:ℕ):ℝ))
  rw [← mul_assoc]
  refine (mul_le_mul g b hp.le (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) n)]

/-- The minimum is little-o of n divided by any fixed real power of log n. -/
theorem minimum_log_power (A : ℝ) :
    (fun n : ℕ => (minimum n : ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^A) := by
  obtain ⟨d,hd⟩ := exists_nat_gt A
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨i,hi⟩ := eventually_atTop.1 ((beats_log_power d hc).and (eventually_ge_atTop 64000))
  have h := (hi i le_rfl).2
  filter_upwards [eventually_ge_atTop (8000*(quota i)^3),eventually_ge_atTop 64000] with n hn nh
  obtain ⟨p,hp,sp,f⟩ := prime_frame ((by omega : 1 ≤ i).trans (quota_ge i)) hn
  obtain ⟨s,si,l,u⟩ := last_fit quota quota_ge sp
  obtain ⟨small,hs⟩ := hi s si
  exact compare_power hd.le (log_scale n nh) (rate_log_upper hs f u)
    (by omega) (size_at_scale hs hp f l u) small

end MCap
