import TripleConic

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

theorem parity (S L : Finset (PG F)) :
    (L ∩ oddSecants S).card % 2 = (∑ l ∈ L, multiplicity S l) % 2 := by
  have e : L ∩ oddSecants S = L.filter (fun l => Odd (multiplicity S l)) := by
    ext; simp [oddSecants]
  rw [e,card_filter]
  clear e
  induction L using Finset.induction_on with
  | empty => simp
  | @insert p L hp ih =>
    rw [sum_insert hp,sum_insert hp,Nat.add_mod, Nat.add_mod (multiplicity S p),ih]
    by_cases he : Odd (multiplicity S p)
    · rw [if_pos he]
      rw [Nat.odd_iff] at he
      omega
    rw [if_neg he]
    rw [Nat.odd_iff] at he
    omega

theorem result_even (h : Odd (Fintype.card F)) (S : Finset (PG F)) :
    Even (oddSecants S).card := by
  have u := parity S univ
  rw [univ_inter,first_moment] at u
  rw [Nat.even_iff,u,Nat.mul_mod]
  rw [Nat.odd_iff] at h
  rw [show (Fintype.card F+1)%2=0 by omega,mul_zero]
  decide

theorem inverse (h : Odd (Fintype.card F)) (hs : Even S.card) :
    oddSecants (oddSecants S) = S := by
  ext p
  have t := parity S (linePoints p)
  rw [pinned,inter_comm] at t
  rw [Nat.odd_iff] at h
  rw [Nat.even_iff] at hs
  rw [oddSecants,mem_filter,and_iff_right (mem_univ _),as_inter,Nat.odd_iff,t]
  by_cases hp : p ∈ S <;> simp [hp] <;> omega

theorem incidence (S : Finset (PG F)) :
    (oddSecants S).card ≤ S.card*(Fintype.card F+1) := by
  rw [← omega_sum,← first_moment]
  apply sum_le_sum
  intro l _
  unfold par
  split
  · rename_i h
    rw [Nat.odd_iff] at h
    omega
  exact Nat.zero_le _

theorem arcs (S : Finset (PG F)) :
    S.card*(Fintype.card F+2) ≤ (oddSecants S).card + S.card^2 := by
  have h := sum_le_sum (s:=univ) (fun l (_ : l ∈ (univ : Finset (PG F))) =>
    (arc_line (multiplicity S l)).1)
  rw [← mul_sum,sum_add_distrib,omega_sum,first_moment,second_moment] at h
  nlinarith

theorem smooth (A R : Finset (PG F)) :
    (oddSecants (A ∆ R)).card ≤ (oddSecants A).card + R.card*(Fintype.card F+1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hp ih =>
    have e := delta_size (oddSecants (A ∆ R)) (linePoints p)
    rw [line_card] at e
    rw [odd_extend _ hp,card_insert_of_not_mem hp,add_mul,one_mul]
    omega

end Larger.Inverse

end OddSecants
