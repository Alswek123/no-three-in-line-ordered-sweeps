import StepPolarity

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

theorem linear (A B : Finset (PG F)) :
    oddSecants (A ∆ B) = oddSecants A ∆ oddSecants B := by
  induction B using Finset.induction_on with
  | empty =>
    have h : oddSecants (∅ : Finset (PG F)) = ∅ := by
      ext l
      simp [oddSecants,multiplicity]
    rw [delta_empty,h,delta_empty]
  | @insert p B hp ih =>
    rw [odd_extend _ hp,ih,odd_add hp,symmDiff_assoc]

theorem tangent_one (ht : (2:F) ≠ 0) (hp : p ∈ conic F) :
    (oddSecants (conic F) ∩ linePoints p).card = 1 := by
  have t := arc_tallies (arc_conic ht) (linePoints p)
  rw [pinned,if_pos hp,conic_size,line_card,inter_comm _ (oddSecants _)] at t
  omega

theorem arc_eq (S : Finset (PG F)) :
    S.card*(Fintype.card F+2) = (oddSecants S).card + S.card^2 ↔ Arc S := by
  have e := sum_eq_sum_iff_of_le (s:=univ) (fun l (_ : l ∈ (univ : Finset (PG F))) =>
    (arc_line (multiplicity S l)).1)
  rw [← mul_sum,sum_add_distrib,omega_sum,first_moment,second_moment] at e
  simp only [mem_univ,true_implies,(arc_line _).2] at e
  unfold Arc
  rw [← e]
  constructor <;> intro h <;> nlinarith

theorem flag_lower (S L : Finset (PG F)) :
    (L ∩ oddSecants S).card ≤ ∑ l ∈ L,multiplicity S l ∧
    ((L ∩ oddSecants S).card = ∑ l ∈ L,multiplicity S l ↔
      ∀ l ∈ L,multiplicity S l ≤ 1) := by
  have e : L ∩ oddSecants S = L.filter (fun l => Odd (multiplicity S l)) := by
    ext; simp [oddSecants]
  rw [e,card_filter]
  have h (n : ℕ) :
      (if Odd n then 1 else 0) ≤ n ∧ ((if Odd n then 1 else 0) = n ↔ n ≤ 1) := by
    simp only [Nat.odd_iff]
    split <;> omega
  have l := fun i (_ : i ∈ L) => (h (multiplicity S i)).1
  refine ⟨sum_le_sum l,?_⟩
  rw [sum_eq_sum_iff_of_le l]
  simp_rw [(h _).2]

theorem flag_upper (ht : (2:F) ≠ 0) (R : Finset (PG F)) :
    (∑ l ∈ oddSecants (conic F), multiplicity R l) + (conic F ∩ R).card ≤ 2*R.card ∧
    ((∑ l ∈ oddSecants (conic F), multiplicity R l) + (conic F ∩ R).card = 2*R.card ↔
      ∀ p ∈ R,p ∉ conic F → (oddSecants (conic F) ∩ linePoints p).card = 2) := by
  have e : conic F ∩ R = R.filter (fun p => p ∈ conic F) := by ext;simp [and_comm]
  rw [e,card_filter,flags_count,← sum_add_distrib]
  have t : 2*R.card = ∑ _ ∈ R,(2:ℕ) := by simp [mul_comm]
  rw [t]
  have h (p : PG F) :
      (oddSecants (conic F) ∩ linePoints p).card + (if p ∈ conic F then 1 else 0) ≤ 2 ∧
      ((oddSecants (conic F) ∩ linePoints p).card + (if p ∈ conic F then 1 else 0) = 2 ↔
        (p ∉ conic F → (oddSecants (conic F) ∩ linePoints p).card = 2)) := by
    by_cases hp : p ∈ conic F
    · simp [hp,tangent_one ht hp]
    simp [hp,conic_sparse ht p]
  have l := fun i (_ : i ∈ R) => (h i).1
  refine ⟨sum_le_sum l,?_⟩
  rw [sum_eq_sum_iff_of_le l]
  simp_rw [(h _).2]

end Larger.Inverse

end OddSecants
