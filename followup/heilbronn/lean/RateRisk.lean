import RiskSum

namespace Heil.RateRisk
open Finset Filter Risk
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n B : ℕ}

/-- Twice the sum of the first X positive integers. -/
lemma triangular (X : ℕ) :
    (∑ a ∈ Icc 1 X, 2 * (a:ℝ)) = (X:ℝ)*(X+1) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.cast_succ]
    ring

lemma column_bound (B : ℕ) (v : Site n) {a : ℕ} (ha : a ∈ Icc 1 v.1.val) :
    (∑ b ∈ Icc 0 a, ((layer B v a b).card : ℝ)) ≤
      (3*(n:ℝ) + 2*B*n + 2*B) + B*(2*(a:ℝ)) + (2*(B:ℝ)*n)*(1/(a:ℝ)) +
      ∑ b ∈ Ico 1 a, (n:ℝ)/a * (a.gcd b:ℝ) := by
  obtain ⟨ap,ax⟩ := mem_Icc.mp ha
  have han : (a:ℝ)+1 ≤ n := by exact_mod_cast Nat.lt_of_le_of_lt ax v.1.isLt
  apply (sum_le_sum (fun b (_ : b ∈ Icc 0 a) => layer_real (b:=b) B v ap)).trans
  rw [sum_add_distrib,gcd_row ap,sum_const,nsmul_eq_mul,Nat.card_Icc,
      Nat.sub_zero,Nat.cast_add,Nat.cast_one]
  have e : (a:ℝ)*(2*(B:ℝ)*n/a) = 2*(B:ℝ)*n := by
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [←mul_div_assoc,mul_one]
  linarith only [han,e]

/-- The endpoint correction at gaps b=0,a is retained rather than dropped. -/
lemma harmonic_bound (B : ℕ) (v : Site n) :
    ((badPairs B v).card:ℝ) ≤
      (n:ℝ)^2 * (tot n + 4 + 3*B) + (n:ℝ) * (2*B * (1 + harmonic n)) := by
  have h1 : (v.1.val:ℝ) ≤ n := by exact_mod_cast v.1.isLt.le
  have h2 : (v.1.val:ℝ)+1 ≤ n := by exact_mod_cast v.1.isLt
  have hv : ((layer B v 0 0).card : ℝ) ≤ (n:ℝ)^2 := by
    rw [sq]
    exact_mod_cast vertical B v
  have hs := sum_le_sum (fun _ ha => column_bound B v ha)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
      Nat.card_Icc,Nat.add_sub_cancel,←mul_sum,triangular,←mul_sum] at hs
  have main := interior_bound v.1.isLt.le
  unfold triSum at main
  have lin := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 3*(n:ℝ) + 2*B*n + 2*B by positivity)
  have quad := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
      (Nat.cast_nonneg (α:=ℝ) B)
  have harm : harmonic v.1.val ≤ harmonic n := by
    unfold harmonic
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro i hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans v.1.isLt.le⟩
  have err := mul_le_mul_of_nonneg_left harm (show 0 ≤ 2*(B:ℝ)*n by positivity)
  unfold harmonic at err ⊢
  rw [split_layers]
  linarith only [hv,hs,main,lin,quad,err]

lemma harmonic_error (hn : 0 < n) (hb : (B:ℝ) ≤ Real.log n / 8) :
    2*(B:ℝ) * (1 + harmonic n) ≤ n := by
  have hp : (0:ℝ) < n := by positivity
  have ha := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at ha
  have hb' : 2*(B:ℝ) ≤ Real.sqrt n / 2 := by linarith only [hb,ha]
  have hH : 1 + harmonic n ≤ 2*Real.sqrt n := by linarith only [H_bound hn,ha]
  have h0 : 0 ≤ harmonic n := by unfold harmonic; exact sum_nonneg (by intros; positivity)
  apply (mul_le_mul hb' hH (by positivity) (by positivity)).trans
  nlinarith only [Real.sq_sqrt hp.le]

theorem badPairs_bound (v : Site n) (hb : (B:ℝ) ≤ Real.log n / 8) :
    ((badPairs B v).card:ℝ) ≤
      (n:ℝ)^2 * (985/1000 * Real.log n + 5 + 61/100 * (1+Real.log 200)) := by
  have hn := Nat.zero_lt_of_lt v.1.isLt
  have hm : tot n + 4 + 3*B ≤ 985/1000 * Real.log n + 4 + 61/100 * (1+Real.log 200) := by
    linarith only [tot_bound hn,hb]
  apply (harmonic_bound B v).trans
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left (harmonic_error hn hb) (Nat.cast_nonneg (α:=ℝ) n)]

theorem eventually_badPairs :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, (B:ℝ) ≤ Real.log n / 8 → ∀ v : Site n,
      (1001 / (1000 * (n:ℝ)))^2 * ((badPairs B v).card : ℝ) ≤ 9875/10000 * Real.log n := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop
    (100000 * (1 + Real.log 200)))] with n h B hb v
  have hn := Nat.zero_lt_of_lt v.1.isLt
  apply (mul_le_mul_of_nonneg_left (badPairs_bound v hb) (sq_nonneg (1001/(1000*(n:ℝ))))).trans
  rw [←mul_assoc,←mul_pow,show 1001/(1000*(n:ℝ))*n = (1001/1000:ℝ) by field_simp; ring]
  linarith only [h,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 200)]

end
end Heil.RateRisk

