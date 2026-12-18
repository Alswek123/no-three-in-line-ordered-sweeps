import MaxRateLog

/-! A positive constant in the exponential rate for ordinary maximal caps. -/
namespace MCap
open Filter

lemma toll_small {s : ℕ} (hs : 100 ≤ s) : 128*64000^2*16*500*s^2 < 2^s := by
  induction s,hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

lemma rich_rate {s p n : ℕ} (hs : 64000 ≤ s) (f : Frame p n) (up : p < quota (s+1)) :
    toll (2^s) * Real.log n < ((2^s:ℕ):ℝ)^5 := by
  let k := 2^s
  have kp : 0 < k := by unfold k; positivity
  have small : (128:ℝ)*64000^2*16*500*(s:ℝ)^2 < k := by
    exact_mod_cast toll_small (by omega : 100 ≤ s)
  have b : Real.log n ≤ 500*(s:ℝ)^2 := by
    refine (rate_log_upper hs f up).trans ?_
    have t := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0<s) : (0:ℝ)<s)
    have : (0:ℝ) ≤ s := by positivity
    nlinarith only [t,this]
  calc
    _ ≤ toll k * (500*(s:ℝ)^2) :=
      mul_le_mul_of_nonneg_left b (by unfold toll; positivity)
    _ = (k:ℝ)^4 * (128*64000^2*16*500*(s:ℝ)^2) := by unfold toll; ring
    _ < (k:ℝ)^4*k := mul_lt_mul_of_pos_left small (by positivity)
    _ = _ := (pow_succ _ _).symm

lemma ratio_rate {s p n : ℕ} (hs : 64000 ≤ s) (f : Frame p n)
    (pp : quota s ≤ p) (up : p < quota (s+1)) :
    (202:ℝ) / ((2^s:ℕ):ℝ) ≤ Real.exp (-(1/2000:ℝ) * (Real.log n / Real.log (Real.log n))) := by
  have l := log_scale s hs
  have a := rate_log_lower hs f pp
  have b := rate_log_upper hs f up
  have r : (64000:ℝ) ≤ s := by exact_mod_cast hs
  have e : Real.log n / Real.log (Real.log n) ≤ 500*s := by
    rw [div_le_iff₀ (by linarith only [a,l])]
    exact b.trans (mul_le_mul_of_nonneg_left a (by positivity))
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_div (by norm_num) (by positivity),Real.log_pow,Real.log_exp]
  nlinarith only [e,r,half_log_two,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 202)]

lemma size_at_scale {s p n : ℕ} (hs : 64000 ≤ s) (hp : p.Prime) (f : Frame p n)
    (pp : quota s ≤ p) (up : p < quota (s+1)) :
    2^s * minimum n ≤ 202*n := by
  have hk : 100 ≤ 2^s := by have := Nat.lt_two_pow_self (n:=s); omega
  have hs' : 8 ≤ s := by omega
  obtain ⟨D,dp,d,rich⟩ := scale_rate hs'
  obtain ⟨a,b⟩ := room_rate hs' d pp
  obtain ⟨q,m,h,km,pk,div,dm,big⟩ := choose_parameters hp hk dp a b
  exact finite_bound h f km pk div dm big ((rich_rate hs f up).trans_le rich)

lemma ratio_of_size {s n : ℕ} (u : 2^s * minimum n ≤ 202*n) :
    (minimum n:ℝ) ≤ n * ((202:ℝ)/((2^s:ℕ):ℝ)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm,mul_comm (n:ℝ)]
  exact_mod_cast u

lemma bound_at_scale {s p n : ℕ} (hs : 64000 ≤ s) (hp : p.Prime) (f : Frame p n)
    (pp : quota s ≤ p) (up : p < quota (s+1)) :
    (minimum n:ℝ) ≤ n * Real.exp (-(1/2000:ℝ) * (Real.log n / Real.log (Real.log n))) := by
  exact (ratio_of_size (size_at_scale hs hp f pp up)).trans
    (mul_le_mul_of_nonneg_left (ratio_rate hs f pp up) (Nat.cast_nonneg _))

theorem rate_from {s₀ n : ℕ} (h : 64000 ≤ s₀) (hn : 8000*(quota s₀)^3 ≤ n) :
    (minimum n:ℝ) ≤ n * Real.exp (-(1/2000:ℝ) * (Real.log n / Real.log (Real.log n))) := by
  obtain ⟨p,hp,sp,f⟩ := prime_frame ((by omega : 1 ≤ s₀).trans (quota_ge s₀)) hn
  obtain ⟨s,hs,l,u⟩ := last_fit quota quota_ge sp
  exact bound_at_scale (h.trans hs) hp f l u

theorem minimum_rate :
    ∀ᶠ n : ℕ in atTop, (minimum n:ℝ) ≤
      n * Real.exp (-(1/2000:ℝ) * (Real.log n / Real.log (Real.log n))) :=
  eventually_atTop.mpr ⟨8000*(quota 64000)^3,fun _ hn => rate_from le_rfl hn⟩

theorem all_large_boards_rate :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℤ × ℤ), Maximal n S ∧ (S.card:ℝ) ≤
      n * Real.exp (-(1/2000:ℝ) * (Real.log n / Real.log (Real.log n))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 minimum_rate
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨S,hs,sz⟩ := minimum_spec n
  exact ⟨S,hs,by rw [sz]; exact hN n hn⟩

end MCap
