import DenseGcd
import Mathlib.NumberTheory.Bertrand

namespace Dense

/-- Pick a new prime from (2^i,2^(i+1)] at each step. The final clause
records the invariant ensuring that the next prime is a new factor. -/
theorem scales (r : ℕ) : ∃ q : ℕ,
    2^r ≤ q ∧ q ≤ 2^(r^2) ∧ (3/2:ℝ)^r ≤ R q ∧
    ∀ p : ℕ, p.Prime → p ∣ q → p ≤ 2^r := by
  induction r with
  | zero =>
    refine ⟨1, by norm_num, by norm_num, ?_, ?_⟩
    · simp [R]
    · intro p hp hd
      exact Nat.le_of_dvd (by decide) hd
  | succ r ih =>
    obtain ⟨q,lo,hi,g,small⟩ := ih
    have z : 0 < (2:ℕ)^r := by positivity
    have hq := lt_of_lt_of_le z lo
    obtain ⟨p,hp,pl,pu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^r) z.ne'
    have pn : ¬p ∣ q := fun d => not_le_of_gt pl (small _ hp d)
    have pu' : p ≤ 2^(r+1) := by rw [pow_succ']; exact pu
    refine ⟨q*p, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul lo hp.two_le
    · calc
        _ ≤ 2^(r^2)*2^(r+1) := Nat.mul_le_mul hi pu'
        _ = 2^(r^2+(r+1)) := (pow_add _ _ _).symm
        _ ≤ 2^((r+1)^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 3/2)).trans (R_step hp hq pn)
    · intro b hb hd
      rcases hb.dvd_mul.mp hd with h|h
      · exact (small b hb h).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (Nat.le_of_dvd hp.pos h).trans pu'

theorem board_prime (q : ℕ) (hq : 0 < q) :
    ∃ P : ℕ, P.Prime ∧ 4*q < P ∧ P ≤ 8*q := by
  obtain ⟨P,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (4*q) (by omega)
  exact ⟨P,hp,h1,by omega⟩

end Dense
