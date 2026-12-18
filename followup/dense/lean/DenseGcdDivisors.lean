import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Dense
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

lemma count_dividing {q d : ℕ} (hd : d ∈ q.divisors) :
    (∑ s ∈ Icc 1 q, if d ∣ s then (d.totient:ℝ) else 0) =
      (d.totient:ℝ) / d * q := by
  obtain ⟨dvd,nq⟩ := Nat.mem_divisors.mp hd
  have hp := Nat.pos_of_dvd_of_pos dvd (Nat.pos_of_ne_zero nq)
  rw [←sum_filter]
  have e : (∑ s ∈ Icc 1 q with d ∣ s, (d.totient:ℝ)) =
      ∑ _j ∈ Icc 1 (q/d), (d.totient:ℝ) := by
    symm
    apply sum_bij (fun j _ => d*j)
    · intro j hj
      obtain ⟨jp,jm⟩ := mem_Icc.mp hj
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp jp,?_⟩,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp jm
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro x hx
      obtain ⟨hx,k,rfl⟩ := mem_filter.mp hx
      obtain ⟨xp,xm⟩ := mem_Icc.mp hx
      refine ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left xp,(Nat.le_div_iff_mul_le hp).mpr ?_⟩,rfl⟩
      rwa [mul_comm]
    · intros; rfl
  rw [e,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have h : ((q/d:ℕ):ℝ) * d = q := by exact_mod_cast Nat.div_mul_cancel dvd
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  rw [mul_right_comm,h,mul_comm]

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

end
end Dense
