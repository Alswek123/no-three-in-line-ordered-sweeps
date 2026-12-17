import ShufflePlot
import ShuffleCost

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

/-- Uniform restriction probability, also for linear m. -/
theorem falling_cost (n m : ℕ) (hu : m ≤ n) :
    (m:ℝ)*(Real.log n - 1) ≤
      Real.log (n.factorial:ℝ) - Real.log ((n-m).factorial:ℝ) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have u : m ≤ n := by omega
      have q := ih n u
      have step : (m:ℝ) * (Real.log ((n:ℝ)+1) - Real.log n) ≤ 1 := by
        rcases n.eq_zero_or_pos with e|p
        · have : m = 0 := by omega
          simp [this]
        have hn : (0:ℝ) < n := by exact_mod_cast p
        have h := log_tangent hn (show 0 < (n:ℝ)+1 by positivity)
        have w := sub_nonneg.mpr (Real.log_le_log hn (show (n:ℝ) ≤ n + 1 by linarith))
        linarith only [h,mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast u) w]
      have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      rw [Nat.succ_sub_succ_eq_sub,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ,
        Real.log_mul (by positivity) hp.ne']
      linarith only [q,step]

theorem restriction (n m : ℕ) (hu : m ≤ n) (hn : 30000 ≤ Real.log n) :
    ((n-m).factorial:ℝ) / n.factorial ≤
      Real.exp ((m:ℝ) * (Real.log (Real.log n) - Real.log n)) := by
  have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hq : (0:ℝ) < (n-m).factorial := by exact_mod_cast Nat.factorial_pos _
  apply (Real.log_le_iff_le_exp (div_pos hq hp)).mp
  rw [Real.log_div hq.ne' hp.ne']
  linarith only [falling_cost n m hu,mul_le_mul_of_nonneg_left (iterated_one hn)
    (show 0 ≤ (m:ℝ) by positivity)]

theorem random_permutation : permutationStatement := by
  intro n m hn hm hu hr
  calc
    _ ≤ ((caps n m).card:ℝ) * (n-m).factorial / n.factorial := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast winner_count n m
    _ ≤ ((caps n m).card:ℝ) * Real.exp ((m:ℝ)*(Real.log (Real.log n) - Real.log n)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (restriction n m hu hn) (by positivity)
    _ ≤ _ := family_tail (by omega) hn hm (by omega) hr
      (U := univ) (by simp [Site])
      (fun T ht => ⟨((in_caps T).mp ht).1,((in_caps T).mp ht).2,subset_univ _⟩)

end Shuffle
end Reveal
