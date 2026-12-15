import StepMod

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

theorem easy_pencil (R : Finset (PG F)) :
    (oddSecants R).card ≤ R.card*Fintype.card F+1 := by
  by_cases he : R=∅
  · have t := incidence R
    rw [he,card_empty,zero_mul] at t ⊢
    omega
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
  have i (l : PG F) (_ : l ∈ (univ : Finset (PG F))) :
      par (multiplicity R l) + (if l ∈ linePoints p then multiplicity R l else 0) ≤
      multiplicity R l + (if l ∈ linePoints p then 1 else 0) := by
    unfold par
    simp only [Nat.odd_iff]
    split_ifs <;> omega
  have u := sum_le_sum i
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,omega_sum,
    pinned,if_pos hp,first_moment,sum_const,nsmul_eq_mul,mul_one,line_card] at u
  nlinarith

theorem residue {a w u : ℕ} (t : w+a^2 ≤ u+1) (m : (w+2*a)%4=u%4) :
    w+a^2+a%2 ≤ u := by
  have s : a^2%4=a%2 := by
    rw [sq,Nat.mul_mod]
    rcases (show a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 by omega) with h|h|h|h <;>
      rw [h] <;> omega
  omega

theorem arc_deletion (ht : (2:F) ≠ 0) (R : Finset (PG F)) :
    (oddSecants (conic F \ R)).card+(conic F ∩ R).card^2=
      Fintype.card F+1 + (conic F ∩ R).card*Fintype.card F := by
  have e := card_sdiff_add_card_inter (conic F) R
  rw [conic_size] at e
  have a := (arc_eq (conic F \ R)).mpr (by
    intro l
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (arc_conic ht l))
  nlinarith [congrArg (fun x : ℕ => x^2) e,
    congrArg (fun x : ℕ => x*(conic F ∩ R).card) e,
    congrArg (fun x : ℕ => x*Fintype.card F) e]

theorem quadratic (h : Odd (Fintype.card F)) (R : Finset (PG F)) (he : Even R.card) :
    (oddSecants (conic F ∆ R)).card + (conic F ∩ R).card^2 + (conic F ∩ R).card%2 ≤
      Fintype.card F+1+R.card*Fintype.card F := by
  apply residue _ (delta_mod h R he)
  have e : (conic F \ R) ∆ (R \ conic F) = conic F ∆ R := by
    ext p
    simp only [mem_symmDiff,mem_sdiff]
    tauto
  have k := delta_size (oddSecants (conic F \ R)) (oddSecants (R \ conic F))
  rw [← linear,e] at k
  have i := card_sdiff_add_card_inter R (conic F)
  rw [inter_comm R] at i
  nlinarith only [k,arc_deletion (odd_char h) R,easy_pencil (R \ conic F),
    congrArg (fun x : ℕ => x*Fintype.card F) i,
    Nat.zero_le (oddSecants (conic F \ R) ∩ oddSecants (R \ conic F)).card]

end Larger.Inverse

end OddSecants
