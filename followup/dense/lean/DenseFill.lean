import DensePrimes
import DenseGrowth
import Mathlib.Data.Nat.Find

namespace Dense
open Finset

lemma last_fit (f : ℕ → ℕ) (hf : ∀ i, i ≤ f i) {s n : ℕ} (hs : f s ≤ n) :
    ∃ i : ℕ, s ≤ i ∧ f i ≤ n ∧ n < f (i+1) := by
  let p := fun i => f i ≤ n
  have sn : s ≤ n := (hf s).trans hs
  let i := Nat.findGreatest p n
  refine ⟨i, Nat.le_findGreatest (P := p) sn hs, Nat.findGreatest_spec (P := p) sn hs, ?_⟩
  by_contra! e
  exact Nat.findGreatest_is_greatest (P := p) (Nat.lt_succ_self i) ((hf _).trans e) e

lemma R_multiple {q m : ℕ} (hm : 0 < m) (h : q ∣ m) : R q ≤ R m := by
  rw [R_totient,R_totient]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans h,hm.ne'⟩
  · intros; positivity

/-- Increase a good scale by an integral factor to fill an arbitrary board.
This preserves all divisor contributions to R. -/
lemma fill_multiple {Q n : ℕ} (hQ : 0 < Q) (hs : 65*Q^2 ≤ n) :
    ∃ q : ℕ, Q ≤ q ∧ R Q ≤ R q ∧ 65*q^2 ≤ n ∧ n ≤ 260*q^2 := by
  have b (i : ℕ) : i ≤ 65*(Q*i)^2 := by
    have e : i ≤ Q*i := Nat.le_mul_of_pos_left i hQ
    have f := Nat.le_self_pow (by decide : 2 ≠ 0) (Q*i)
    omega
  obtain ⟨i,hi,lo,up⟩ := last_fit _ b (s := 1) (n := n) (by simpa using hs)
  have pos : 0 < Q*i := Nat.mul_pos hQ hi
  refine ⟨Q*i,Nat.le_mul_of_pos_right Q hi,R_multiple pos (dvd_mul_right _ _),lo,?_⟩
  have e : Q*(i+1) ≤ 2*(Q*i) := by
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left Q (by omega)
  have := Nat.pow_le_pow_left e 2
  nlinarith only [this,up]

def budget (r : ℕ) := 65*(2^(r^2))^2

lemma budget_ge (r : ℕ) : r ≤ budget r := by
  have a := Nat.le_self_pow (by decide : 2 ≠ 0) r
  have b := Nat.lt_two_pow_self (n := r^2)
  have c := Nat.le_self_pow (by decide : 2 ≠ 0) (2^(r^2))
  unfold budget
  omega

lemma budget_log {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) (hu : n < budget (r+1)) :
    Real.log n ≤ 264*(r:ℝ)^2 := by
  let q : ℕ := 2^((r+1)^2)
  have v : n ≤ (8*q)^2+q^2 := by
    rw [show (8*q)^2+q^2 = 65*q^2 by ring]
    exact hu.le
  have z : 0 < q := by unfold q; positivity
  have y := log_board (r := r+1) (by omega) z (le_refl _) (le_refl (8*q))
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [Nat.cast_add r 1, Nat.cast_one] at y
  refine (Real.log_le_log (by positivity) (Nat.cast_le.mpr v)).trans (y.trans ?_)
  nlinarith only [rr]

end Dense
