import MomStop
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Heil.Mom
noncomputable section
set_option maxHeartbeats 2300000
variable {n B H R K : ℕ} {x m β : ℝ}

/-- Work at x = n^(1/30), so all powers in the remaining bounds are integral. -/
structure Scale (n R : ℕ) (x β : ℝ) : Prop where
  lo : 1 ≤ x
  eq : x ^ 30 = n
  rlo : 0 < R
  lower : x ^ 5 ≤ 2 * (R : ℝ)
  upper : (R:ℝ) ≤ x ^ 5
  log : 1 + Real.log n ≤ 30 * x
  bound : β * x ^ 3 = 1

theorem natural_scale (hn : 1 ≤ n) :
    Scale n ⌊(n:ℝ)^(1/6:ℝ)⌋₊ ((n:ℝ)^(1/30:ℝ)) ((n:ℝ)^(-1/10:ℝ)) := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one np
  have h1 := Real.one_le_rpow np (show (0:ℝ) ≤ 1/30 by norm_num)
  have he : ((n:ℝ)^(1/30:ℝ))^5 = (n:ℝ)^(1/6:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hr := Nat.floor_pos.mpr (Real.one_le_rpow np (show (0:ℝ) ≤ 1/6 by norm_num))
  refine ⟨h1, ?_, hr, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  · rw [he]
    have hu : (1:ℝ) ≤ ⌊(n:ℝ)^(1/6:ℝ)⌋₊ := by exact_mod_cast hr
    linarith only [hu, Nat.lt_floor_add_one ((n:ℝ)^(1/6:ℝ))]
  · rw [he]
    exact Nat.floor_le (by positivity)
  · have t := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n:ℝ)^(1/30:ℝ) by positivity)
    rw [Real.log_rpow hp] at t
    linarith only [t]
  · rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    norm_num

lemma Scale.ratio (s : Scale n R x β) : (n:ℝ) / R ≤ 2 * x ^ 25 := by
  have hx := s.lo
  have hr := s.rlo
  rw [div_le_iff₀ (by positivity : (0:ℝ) < R)]
  calc
    _ = x^25 * x^5 := by rw [← pow_add, ← s.eq]
    _ ≤ x^25 * (2 * R) := mul_le_mul_of_nonneg_left s.lower (pow_nonneg (by linarith) _)
    _ = _ := by ring

lemma Scale.ratio' (s : Scale n R x β) : 1 + (n:ℝ) / R ≤ 3 * x ^ 25 := by
  linarith only [s.ratio, one_le_pow₀ s.lo (n := 25)]

def commonCoeff (B : ℕ) := (4*(B:ℝ)+1)*3*(2*B+1)*3

lemma Scale.common (s : Scale n R x β) (B : ℕ) :
    commonBudget n B R ≤ commonCoeff B * x ^ 57 := by
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one s.lo
  have hu : 2*(n:ℝ)+1 ≤ 3*x^30 := by
    rw [← s.eq]
    linarith only [one_le_pow₀ s.lo (n := 30)]
  calc
    _ ≤ (4*(B:ℝ)+1)*(3*x^30)*(2*B+1)*(3*x^25) := by
      unfold commonBudget
      gcongr
      exact s.ratio'
    _ = commonCoeff B * x^55 := by unfold commonCoeff; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.lo (by decide))
      (by unfold commonCoeff; positivity)

lemma Scale.block (s : Scale n R x β) (K : ℕ) :
    ((2*(R:ℝ)+1)^2+K*3)^2 ≤ (9+(K:ℝ)*3)^2 * x^27 := by
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one s.lo
  have h₁ : 2*(R:ℝ)+1 ≤ 3*x^5 := by
    linarith only [s.upper, one_le_pow₀ s.lo (n := 5)]
  have h₂ : (2*(R:ℝ)+1)^2+K*3 ≤ (9+(K:ℝ)*3)*x^10 := by
    calc
      _ ≤ (3*x^5)^2 + K*3*x^10 :=
        add_le_add (pow_le_pow_left₀ (by positivity) h₁ _)
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ s.lo))
      _ = _ := by ring
  calc
    _ ≤ ((9+(K:ℝ)*3)*x^10)^2 := pow_le_pow_left₀ (by positivity) h₂ _
    _ = (9+(K:ℝ)*3)^2 * x^20 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.lo (by decide)) (by positivity)

lemma Scale.pencil (s : Scale n R x β) (K : ℕ) :
    2*((K*3:ℝ)*n+24*n*(1+Real.log n))/R ≤ (4*(K*3+24*30:ℝ)) * x^27 := by
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one s.lo
  calc
    _ = 2*((K*3:ℝ)+24*(1+Real.log n))*((n:ℝ)/R) := by ring
    _ ≤ 2*((K*3:ℝ)*x + 24*(30*x))*((n:ℝ)/R) := by
      have h₀ : (K*3:ℝ) ≤ K*3*x := le_mul_of_one_le_right (by positivity) s.lo
      gcongr
      exact s.log
    _ ≤ 2*((K*3:ℝ)*x + 24*(30*x))*(2*x^25) :=
      mul_le_mul_of_nonneg_left s.ratio (by positivity)
    _ = 4*(K*3+24*30:ℝ)*x^26 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.lo (by decide)) (by positivity)

def dualCoeff (B H K : ℕ) : ℝ :=
  Risk.vCap B H K ^ 2 * (((9+(K:ℝ)*3)^2 + 4*(K*3+24*30:ℝ)) + 2*(K*3)*(2*B)*3)

lemma Scale.dual (s : Scale n R x β) (B H K : ℕ) :
    dualBudget n B H R K R ≤ dualCoeff B H K * x^27 := by
  have hu : (n:ℝ)/R+1 ≤ 3*x^27 := by
    rw [add_comm]
    exact s.ratio'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.lo (by decide))
      (by norm_num))
  unfold dualBudget dualCoeff
  rw [mul_assoc (Risk.vCap B H K ^ 2), add_mul, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (s.block K) (s.pencil K)) ?_)
    (sq_nonneg _)
  rw [mul_assoc _ 3]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end
end Heil.Mom
