import GrowthStep

open Finset
noncomputable section
namespace Reveal
namespace Sparse
variable {n m k : ℕ} {U : Finset (Site n)} {C : ℝ}

theorem local_log (hc : Charges U C) (hn : 0 < U.card) (hm : 2*m ≤ U.card)
    (h : 4*C*(m:ℝ)^2 ≤ (U.card:ℝ)) (hk : k < m) :
    (U.card:ℝ)*(Real.log (a U k) + Real.log ((U.card-k:ℕ):ℝ) -
      Real.log (a U (k+1)) - Real.log ((k+1:ℕ):ℝ)) ≤ 4*loss C k := by
  obtain ⟨s,g⟩ := budget hc hm h hk
  unfold growth at g
  unfold step at s
  have p := nonempty hc hn hm h hk.le
  have q := nonempty hc hn hm h (show k+1 ≤ m by omega)
  have u : 0 < ((U.card-k:ℕ):ℝ) := by exact_mod_cast (show 0 < U.card-k by omega)
  have v : 0 < ((k+1:ℕ):ℝ) := by positivity
  have f := log_tangent (mul_pos q v) (mul_pos p u)
  rw [Real.log_mul q.ne' v.ne',Real.log_mul p.ne' u.ne'] at f
  rw [Nat.cast_sub (by omega : k ≤ U.card),Nat.cast_add,Nat.cast_one] at f ⊢
  have qn : 0 ≤ loss C k := by
    cases k with
    | zero => simp [loss]
    | succ k =>
      have h0 := hc.nn
      simp only [loss,Nat.cast_succ,add_sub_cancel_right]
      positivity
  by_cases z : 0 ≤ Real.log (a U k) + Real.log ((U.card:ℝ)-k) -
      Real.log (a U (k+1)) - Real.log ((k:ℝ)+1)
  · apply le_of_mul_le_mul_right _ p
    linarith only [s,f,mul_le_mul_of_nonneg_right g z]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.mp z).le)
      (by positivity)

theorem total_log (hc : Charges U C) (hn : 0 < U.card) (hm : 2*m ≤ U.card)
    (h : 4*C*(m:ℝ)^2 ≤ (U.card:ℝ)) (hk : k ≤ m) :
    (U.card:ℝ)*costOn U k ≤
    (4*C/3)*(k:ℝ)*(k-1)*(k-2) := by
  induction k with
  | zero =>
    have p := nonempty hc hn hm h (show 0 ≤ m by omega)
    have u := Real.log_nonneg (show (1:ℝ) ≤ (inside U 0).card by
      have v : 0 < (inside U 0).card := by unfold a at p; exact_mod_cast p
      exact_mod_cast v)
    simp only [costOn,show (U.card).choose 0 = 1 by simp,Nat.cast_zero,Nat.cast_one,Real.log_one,zero_sub,
      mul_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr u)
  | succ k ih =>
    have z := local_log hc hn hm h (show k < m by omega)
    have c1 : 0 < ((U.card).choose k:ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ U.card)
    have c2 : 0 < ((U.card).choose (k+1):ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k+1 ≤ U.card)
    have c3 : 0 < ((k+1:ℕ):ℝ) := by positivity
    have c4 : 0 < ((U.card-k:ℕ):ℝ) := by exact_mod_cast (show 0 < U.card-k by omega)
    have e : ((U.card).choose (k+1):ℝ)*((k+1:ℕ):ℝ) =
        ((U.card).choose k:ℝ)*((U.card-k:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (U.card) k
    have y := congrArg Real.log e
    rw [Real.log_mul c2.ne' c3.ne',Real.log_mul c1.ne' c4.ne'] at y
    have w := ih (by omega)
    unfold costOn at w ⊢
    unfold a loss at z
    rw [Nat.cast_succ]
    linarith only [z,w,congrArg (fun u : ℝ => (U.card:ℝ)*u) y]

end Sparse
end Reveal
