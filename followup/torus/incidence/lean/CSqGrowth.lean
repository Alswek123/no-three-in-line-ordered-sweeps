import CSqDivisor
/-! Absorb the divisor loss in an arbitrarily small positive power. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

variable {K N B : ℕ}

def cutoff (K k : ℕ) : ℕ := (2*K)^(2*k) * ((4*k)^(4*k))^(2^(4*k))

lemma amortize (hk : 0 < k) (hn : cutoff K k < n) (hd : d ≤ n) :
    (2*K*d.divisors.card^2)^k < n := by
  have hb := (divisor_bound (show 0 < 4*k by omega) d).trans (Nat.mul_le_mul_left _ hd)
  have hn' : 0 < n := Nat.zero_lt_of_lt hn
  have hu : ((2*K*d.divisors.card^2)^k)^2 < n^2 := by
    rw [← pow_mul,mul_pow,← pow_mul,Nat.mul_comm k,← Nat.mul_assoc 2 2 k,
      show 2*2=4 by decide]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) ?_
    rw [← Nat.mul_assoc,← cutoff, sq n]
    exact Nat.mul_lt_mul_of_pos_right hn hn'
  exact lt_of_not_ge fun he => not_le.mpr hu (Nat.pow_le_pow_left he 2)

lemma below_self (x : ℕ) (hk : 0 < k) : x ≤ x^k := by
  cases x with
  | zero => exact Nat.zero_le _
  | succ x => exact (pow_one _).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos x) hk)

theorem many_bad (hk : 0 < k) (hn : cutoff K k < n) (hd : d ≤ n) (hs : n ≤ N)
    (he : N^2 ≤ K*d.divisors.card^2*(N+B)) :
    n^(2*k-1) < B^k := by
  have hh := amortize hk hn hd
  have hp : 0 < n := Nat.zero_lt_of_lt hn
  have h1 : 2*K*d.divisors.card^2 < n := lt_of_le_of_lt (below_self _ hk) hh
  have h2 : N < B := by
    by_contra! h
    have hm : N^2 ≤ 2*K*d.divisors.card^2 * N := calc
      _ ≤ K*d.divisors.card^2*(N+N) := he.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))
      _ = _ := by ring
    rw [sq] at hm
    exact (not_le_of_gt (lt_of_lt_of_le h1 hs))
      (Nat.le_of_mul_le_mul_right hm (lt_of_lt_of_le hp hs))
  have h3 : n^2 ≤ 2*K*d.divisors.card^2 * B := calc
    _ ≤ N^2 := Nat.pow_le_pow_left hs 2
    _ ≤ K*d.divisors.card^2*(B+B) := he.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2.le _))
    _ = _ := by ring
  have h4 := Nat.pow_le_pow_left h3 k
  rw [← pow_mul,mul_pow] at h4
  have h5 := lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_pos_right hh
    (pow_pos (Nat.zero_lt_of_lt h2) k))
  rw [show 2*k = (2*k-1)+1 by omega,pow_succ,mul_comm _ n] at h5
  exact lt_of_mul_lt_mul_left h5 hp.le

end
end TorusCount
