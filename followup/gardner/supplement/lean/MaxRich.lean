import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.NumberTheory.Bertrand

namespace MCap
open Finset
noncomputable section
set_option maxHeartbeats 1200000

lemma gcd_totient_sum {q : ℕ} (hq : 0 < q) (s : ℕ) :
    (Nat.gcd q s : ℝ) = ∑ d ∈ q.divisors, if d ∣ s then (d.totient:ℝ) else 0 := by
  have e : q.divisors.filter (fun d => d ∣ s) = (Nat.gcd q s).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hq.ne',
      (Nat.gcd_pos_of_pos_left s hq).ne',ne_eq,not_false_eq_true,and_true]
  rw [←sum_filter,e,←Nat.cast_sum,Nat.sum_totient]

lemma divisors_step {p q : ℕ} (hp : p.Prime) (hq : 0 < q) :
    (q*p).divisors = q.divisors ∪ q.divisors.image (fun d => p*d) := by
  have pos := Nat.mul_pos hq hp.pos
  ext a
  rw [Nat.mem_divisors,mem_union,mem_image]
  constructor
  · rintro ⟨⟨b,h⟩,_⟩
    have dv : p ∣ a*b := h ▸ dvd_mul_left p q
    rcases hp.dvd_mul.mp dv with ⟨d,rfl⟩|⟨d,rfl⟩
    · right
      rw [Nat.mul_comm q p,Nat.mul_assoc] at h
      exact ⟨d,Nat.mem_divisors.mpr ⟨⟨b,Nat.eq_of_mul_eq_mul_left hp.pos h⟩,hq.ne'⟩,rfl⟩
    · left
      rw [Nat.mul_comm q p,Nat.mul_left_comm a p d] at h
      exact Nat.mem_divisors.mpr ⟨⟨d,Nat.eq_of_mul_eq_mul_left hp.pos h⟩,hq.ne'⟩
  · intro h
    refine ⟨?_,pos.ne'⟩
    rcases h with h|⟨d,hd,rfl⟩
    · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp h).1 _
    · rw [Nat.mul_comm q p]
      exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hd).1

/-- Sum of the totient weights for one modulus. -/
def R (q : ℕ) : ℝ := ∑ d ∈ q.divisors, (d.totient : ℝ) / d

theorem R_step_exact {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (h : ¬ p ∣ q) :
    R (q*p) = (2-1/(p:ℝ)) * R q := by
  have dis : Disjoint q.divisors (q.divisors.image fun d => p*d) := by
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨d,_,rfl⟩ := mem_image.mp ha'
    exact h ((dvd_mul_right p d).trans (Nat.mem_divisors.mp ha).1)
  have inj : Function.Injective (fun d : ℕ => p*d) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
  rw [R,R,divisors_step hp hq,sum_union dis,sum_image inj.injOn,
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
    rw [R]
    exact sum_nonneg fun _ _ => by positivity
  have pp := hp.pos
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have inv : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) p2
  rw [R_step_exact hp hq h]
  exact mul_le_mul_of_nonneg_right (by linarith only [inv]) hq'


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

end
end MCap
