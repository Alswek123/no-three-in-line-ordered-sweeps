import LargeWitness

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p q : Bi K} {z : K × K} {m : ℕ}

theorem Thick.dvd (h : Thick z m p) (dv : p ∣ q) : Thick z m q := by
  obtain ⟨v,rfl⟩ := dv
  exact h.mul_right _

theorem peel (hp : p ≠ 0) : ∃ r v, Squarefree r ∧ p = r*v^2 := by
  generalize hn : td p = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h : Squarefree p
    · exact ⟨p,1,h,by simp⟩
    unfold Squarefree at h
    push_neg at h
    obtain ⟨b,⟨c,hc⟩,hb⟩ := h
    have nb := left_ne_zero_of_mul (left_ne_zero_of_mul (hc ▸ hp : b*b*c ≠ 0))
    have nc := right_ne_zero_of_mul (hc ▸ hp : b*b*c ≠ 0)
    have e := hn
    rw [hc,td_mul (mul_ne_zero nb nb) nc,td_mul nb nb] at e
    have d : td b ≠ 0 := fun en => hb (unit_td nb en)
    obtain ⟨r,v,sq,ev⟩ := ih (td c) (by omega) nc rfl
    exact ⟨r,b*v,sq,by rw [hc,ev];ring⟩

theorem square_or_odd [IsAlgClosed K] (hp : p ≠ 0) :
    (∃ v, p=v^2) ∨ ∃ r v, Squarefree r ∧ 0 < td r ∧ p=r*v^2 := by
  obtain ⟨r,v,sq,e⟩ := peel hp
  rcases Nat.eq_zero_or_pos (td r) with he|he
  · obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq ((r.coeff 0).coeff 0) (by decide : 0 < 2)
    left
    refine ⟨C (C d)*v,?_⟩
    rw [e,const_td he,← hd,map_pow,map_pow,mul_pow]
  exact Or.inr ⟨r,v,sq,he,e⟩

structure RadicalOf (p q : Bi K) : Prop where
  sq : Squarefree q
  dvd : q ∣ p
  cover : ∀ b, Squarefree b → b ∣ p → b ∣ q

theorem radical_ex (hp : p ≠ 0) : ∃ q, RadicalOf p q := by
  obtain ⟨q,n,hq,d,e⟩ := exists_squarefree_dvd_pow_of_ne_zero hp
  refine ⟨q,hq,d,?_⟩
  intro b hb h
  exact (hb.dvd_pow_iff_dvd (Nat.succ_ne_zero n)).mp
    ((h.trans e).trans (pow_dvd_pow _ (Nat.le_succ n)))

theorem RadicalOf.prime (h : RadicalOf p q) (b : Bi K) (hb : Prime b) (d : b ∣ p) :
    b ∣ q := h.cover b hb.squarefree d

end Larger

end OddSecants
