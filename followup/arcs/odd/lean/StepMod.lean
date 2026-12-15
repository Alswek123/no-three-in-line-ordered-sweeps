import StepContact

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

theorem mod_four (S : Finset (PG F)) :
    ((oddSecants S).card+S.card*S.card)%4 = (S.card*(Fintype.card F+2))%4 := by
  induction S using Finset.induction_on with
  | empty =>
    have e : oddSecants (∅ : Finset (PG F))=∅ := by
      ext
      simp [oddSecants,multiplicity]
    simp [e]
  | @insert p S hp ih =>
    have e := delta_size (oddSecants S) (linePoints p)
    rw [line_card,← odd_add hp] at e
    have a := parity S (linePoints p)
    rw [pinned,if_neg hp,inter_comm] at a
    rw [card_insert_of_not_mem hp,add_mul,one_mul,mul_add,add_mul,one_mul,mul_one]
    omega

theorem even_mod (S : Finset (PG F)) (he : Even S.card) :
    (oddSecants S).card%4=(S.card*Fintype.card F)%4 := by
  have t := mod_four S
  obtain ⟨d,ed⟩ := he
  rw [mul_add,ed,show (d+d)*(d+d)=4*(d*d) by ring] at t
  rw [ed]
  omega

theorem twice (a b : ℕ) (h : Odd b) : (2*a*b)%4=(2*a)%4 := by
  obtain ⟨k,rfl⟩ := h
  rw [show 2*a*(2*k+1)=4*(a*k)+2*a by ring]
  omega

theorem delta_mod (h : Odd (Fintype.card F)) (R : Finset (PG F)) (he : Even R.card) :
    ((oddSecants (conic F ∆ R)).card+2*(conic F ∩ R).card)%4=
      (Fintype.card F+1+R.card*Fintype.card F)%4 := by
  have i := delta_size (conic F) R
  rw [conic_size] at i
  have ec : Even (conic F).card := by
    rw [conic_size,Nat.even_iff]
    rw [Nat.odd_iff] at h
    omega
  have ed : Even (conic F ∆ R).card := by
    rw [Nat.even_iff] at he ⊢
    rw [Nat.odd_iff] at h
    omega
  have t := congrArg (fun x : ℕ => x*Fintype.card F) i
  dsimp only at t
  rw [add_mul,add_mul] at t
  have g := even_mod (conic F) ec
  rw [odd_conic_card (odd_char h),conic_size] at g
  have zm := twice (conic F ∩ R).card _ h
  have m := even_mod (conic F ∆ R) ed
  omega

end Larger.Inverse

end OddSecants
