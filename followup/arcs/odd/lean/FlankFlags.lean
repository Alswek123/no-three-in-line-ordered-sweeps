import BandCount

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}
variable {d j k u v w n y h a b c e : ℕ}

theorem tangent_tally (h : Odd (Fintype.card F)) (S : Finset (PG F)) :
    (∑ x ∈ oddSecants (conic F),multiplicity S x)=
      (conic F ∩ S).card+2*(exterior F ∩ S).card := by
  have z (R : Finset (PG F)) : R ∩ S=S.filter (· ∈ R) := by ext;simp [and_comm]
  rw [flags_count,z (conic F),z (exterior F),card_filter,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have i := conic_sparse (odd_char h) p
  by_cases hp : p ∈ conic F
  · have t := tangent_one (odd_char h) hp
    simp [hp,ext_mem,t]
  have r := parity (conic F) (linePoints p)
  rw [pinned,if_neg hp,conic_size,inter_comm,add_zero] at r
  rw [Nat.odd_iff] at h
  simp only [hp,if_false,zero_add,ext_mem]
  split <;> omega

theorem tangent_selected (ht : (2:F) ≠ 0) (sa : A ⊆ conic F) :
    (∑ x ∈ oddSecants (conic F),multiplicity A x)=A.card := by
  rw [flags_count]
  refine Eq.trans (sum_congr rfl (g:=fun _ => 1) ?_) (by simp)
  intro p hp
  exact tangent_one ht (sa hp)

theorem across (L S : Finset (PG F)) :
    (∑ x,if x ∈ L then par (multiplicity S x) else 0)=(L ∩ oddSecants S).card := by
  have t : L ∩ oddSecants S=L.filter (fun x => Odd (multiplicity S x)) := by
    ext;simp [oddSecants]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,t,card_filter]
  rfl

theorem over_lines (L S : Finset (PG F)) :
    (∑ x,if x ∈ L then multiplicity S x else 0)=∑ x ∈ L,multiplicity S x := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

end Larger.Inverse

end OddSecants
