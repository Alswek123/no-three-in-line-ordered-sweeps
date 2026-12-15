import SplitStandard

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
variable {D : Finset (PG F)}

theorem axis_odd (od : Odd B.card) (sub : B ⊆ linePoints l) :
    (oddSecants B).card=B.card*Fintype.card F+1 := by
  have e := (flag_lower B (univ.erase l)).2.mpr (fun _ hx => off_axis sub (mem_erase.mp hx).1.symm)
  have i := sum_erase_add (univ : Finset (PG F)) (multiplicity B) (mem_univ l)
  rw [first_moment,on_axis sub,mul_add,mul_one] at i
  have t : l ∈ oddSecants B := by
    rw [oddSecants,mem_filter,and_iff_right (mem_univ _),on_axis sub]
    exact od
  have u : univ.erase l ∩ oddSecants B = (oddSecants B).erase l := by ext;simp
  rw [u,card_erase_of_mem t] at e
  have pos := card_pos.mpr (show (oddSecants B).Nonempty from ⟨l,t⟩)
  omega

theorem axis_forced (h : 2 ≤ B.card) (w : (oddSecants B).card=B.card*Fintype.card F+1) :
    ∃ l : PG F, B ⊆ linePoints l := by
  have ex : ∃ l, 2 ≤ multiplicity B l := by
    by_contra! bad
    have a : Arc B := fun l => (bad l).le
    have z := (arc_eq B).mpr a
    nlinarith
  obtain ⟨l,b⟩ := ex
  refine ⟨l,?_⟩
  intro p hp
  have i (y : PG F) (_ : y ∈ (univ : Finset (PG F))) :
      par (multiplicity B y) + (if y ∈ linePoints p then multiplicity B y else 0) ≤
      multiplicity B y + (if y ∈ linePoints p then 1 else 0) := by
    unfold par
    simp only [Nat.odd_iff]
    split_ifs <;> omega
  have z := sum_eq_sum_iff_of_le i
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,omega_sum,
    pinned,if_pos hp,first_moment,sum_const,nsmul_eq_mul,mul_one,line_card] at z
  have t := z.mp (by nlinarith) l (mem_univ _)
  rw [mem_line,inc_swap,← mem_line]
  apply Classical.byContradiction
  intro ne
  simp only [if_neg ne,add_zero,par] at t
  split_ifs at t <;> omega

theorem outside_odd (h : Odd (Fintype.card F)) (sub : A ⊆ conic F)
    (oa : Odd A.card) (off : Disjoint (conic F) B) (ob : Odd B.card) :
    Odd (oddSecants (conic F \ A) ∩ oddSecants B).card := by
  let E := conic F \ A
  have ec : Odd E.card := by
    have e := card_sdiff_add_card_eq_card sub
    rw [conic_size] at e
    rw [Nat.odd_iff] at h oa ⊢
    unfold E
    omega
  have g (p : PG F) (hp : p ∈ B) : (oddSecants E ∩ linePoints p).card%2=1 := by
    have n : p ∉ E := fun t => disjoint_left.mp off (mem_sdiff.mp t).1 hp
    rw [inter_comm,parity,pinned,if_neg n,add_zero,Nat.odd_iff.mp ec]
  have z := parity B (oddSecants E)
  rw [flags_count,Finset.sum_nat_mod] at z
  have s : (∑ p ∈ B,(oddSecants E ∩ linePoints p).card%2) = B.card := by
    rw [sum_congr rfl g]
    simp
  rw [s,Nat.odd_iff.mp ob] at z
  exact Nat.odd_iff.mpr z

end Larger.Inverse

end OddSecants
