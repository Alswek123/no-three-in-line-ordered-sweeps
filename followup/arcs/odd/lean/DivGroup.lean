import SplitStandard

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse

theorem divisor_order {G : Type*} [AddCommGroup G] [Finite G] {n : ℕ}
    (dvd : n ∣ Nat.card G) : ∃ H : AddSubgroup G,Nat.card H=n := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    have hn := Nat.pos_of_dvd_of_pos dvd Nat.card_pos
    by_cases one : n=1
    · exact ⟨⊥,by rw [one];simp⟩
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd one
    have hd := dvd
    rw [hk] at hd
    haveI : Fact p.Prime := ⟨hp⟩
    letI := Fintype.ofFinite G
    obtain ⟨x,e⟩ := exists_prime_addOrderOf_dvd_card (G:=G) p (by
      rw [← Nat.card_eq_fintype_card]
      exact dvd_trans (dvd_mul_right p k) hd)
    let P := AddSubgroup.zmultiples x
    have cp : Nat.card P=p := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_zmultiples).trans e
    have kp : 0 < k := Nat.pos_of_dvd_of_pos (show k ∣ n by rw [hk];exact dvd_mul_left _ _) hn
    have lt : k<n := by
      rw [hk]
      exact (lt_mul_of_one_lt_left kp hp.one_lt)
    have q : k ∣ Nat.card (G ⧸ P) := by
      rw [← P.card_mul_index,cp,P.index_eq_card] at hd
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    obtain ⟨K,s⟩ := ih k lt q
    let L := K.comap (QuotientAddGroup.mk' P)
    have t : L.index=K.index := K.index_comap_of_surjective (QuotientAddGroup.mk'_surjective P)
    refine ⟨L,?_⟩
    have u : 0<K.index := by rw [K.index_eq_card];exact Nat.card_pos
    apply mul_right_cancel₀ u.ne'
    rw [← t,L.card_mul_index,← P.card_mul_index,cp,P.index_eq_card,← K.card_mul_index,
      s,t,hk,mul_assoc]

end Larger.Inverse

end OddSecants
