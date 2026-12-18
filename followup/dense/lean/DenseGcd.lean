import DenseBase
import DenseGcdDivisors

namespace Dense
open Finset
noncomputable section
set_option maxHeartbeats 1000000

/-- Average gcd as a sum over positive divisors. The zero case follows the
empty-divisor convention in Mathlib. -/
theorem R_totient (q : ℕ) :
    R q = ∑ d ∈ q.divisors, (d.totient : ℝ) / d := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · simp [R]
  rw [R,div_eq_iff (by positivity)]
  simp_rw [gcd_totient_sum hq]
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun _ hd => count_dividing hd

theorem R_step_exact {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (h : ¬ p ∣ q) :
    R (q*p) = (2-1/(p:ℝ)) * R q := by
  have dis : Disjoint q.divisors (q.divisors.image fun d => p*d) := by
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨d,_,rfl⟩ := mem_image.mp ha'
    exact h ((dvd_mul_right p d).trans (Nat.mem_divisors.mp ha).1)
  have inj : Function.Injective (fun d : ℕ => p*d) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
  rw [R_totient,R_totient,divisors_step hp hq,sum_union dis,sum_image inj.injOn,
      ←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro d hd
  have dv := (Nat.mem_divisors.mp hd).1
  have pp := hp.pos
  have pd := Nat.pos_of_dvd_of_pos dv hq
  have ne : ¬p ∣ d := fun e => h (e.trans dv)
  rw [Nat.totient_mul_of_prime_of_not_dvd hp ne,Nat.cast_mul,Nat.cast_sub pp,
    Nat.cast_one,Nat.cast_mul]
  field_simp
  ring

theorem R_step {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (h : ¬ p ∣ q) :
    (3/2:ℝ) * R q ≤ R (q*p) := by
  have hq' : 0 ≤ R q := by
    rw [R_totient]
    exact sum_nonneg fun _ _ => by positivity
  have pp := hp.pos
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have inv : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) p2
  rw [R_step_exact hp hq h]
  exact mul_le_mul_of_nonneg_right (by linarith only [inv]) hq'

end
end Dense
