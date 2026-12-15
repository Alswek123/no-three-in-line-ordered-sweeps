import TripleBound

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R : Finset (PG F)}

def Arc (S : Finset (PG F)) := ∀ l,multiplicity S l ≤ 2

theorem arc_line (j : ℕ) :
    2*j ≤ par j + j^2 ∧ (2*j = par j + j^2 ↔ j ≤ 2) := by
  by_cases h : j ≤ 2
  · rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> decide
  have t : 2*j < par j+j^2 := by nlinarith
  exact ⟨t.le,iff_of_false t.ne h⟩

theorem arc_conic (ht : (2:F) ≠ 0) : Arc (conic F) := by
  have h := fun l (_ : l ∈ (univ : Finset (PG F))) => (arc_line (multiplicity (conic F) l)).1
  have e : ∑ l, 2*multiplicity (conic F) l =
      ∑ l,(par (multiplicity (conic F) l) + multiplicity (conic F) l ^ 2) := by
    rw [← mul_sum,sum_add_distrib,omega_sum,first_moment,second_moment,odd_conic_card ht,
      conic_size];ring
  exact fun l => (arc_line _).2.mp ((sum_eq_sum_iff_of_le h).mp e l (mem_univ _))

theorem arc_tallies (h : Arc A) (L : Finset (PG F)) :
    (∑ l ∈ L,multiplicity A l) + 2*(L.filter (fun l => multiplicity A l = 0)).card +
      (L ∩ oddSecants A).card = 2*L.card := by
  have e : L ∩ oddSecants A = L.filter (fun l => Odd (multiplicity A l)) := by
    ext; simp [oddSecants]
  rw [e,card_filter,card_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g:=fun _ => 2) ?_) (by simp [mul_comm])
  intro l _
  have hl := h l
  change _ = 2
  generalize multiplicity A l = n at *
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide

def exterior (F : Type*) [Field F] [Fintype F] :=
  univ.filter (fun p => multiplicity (oddSecants (conic F)) p = 2)

def emptyLines (F : Type*) [Field F] [Fintype F] :=
  univ.filter (fun l => multiplicity (conic F) l = 0)

theorem ext_mem : p ∈ exterior F ↔ (oddSecants (conic F) ∩ linePoints p).card = 2 := by
  rw [exterior,mem_filter,and_iff_right (mem_univ _),as_inter]

theorem ext_count (ht : (2:F) ≠ 0) : 2*(exterior F).card = Fintype.card F*(Fintype.card F+1) := by
  let T := oddSecants (conic F)
  have e : 2*(exterior F).card+(∑ p, multiplicity T p) = ∑ p,multiplicity T p ^ 2 := by
    unfold exterior
    rw [card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have hl : multiplicity T p ≤ 2 := by rw [as_inter];exact conic_sparse ht p
    change 2 * (if multiplicity T p = 2 then 1 else 0) + _ = _
    generalize multiplicity T p = n at *
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide
  rw [first_moment,second_moment,show T.card = _ from odd_conic_card ht] at e
  nlinarith

theorem empty_count (ht : (2:F) ≠ 0) :
    2*(emptyLines F).card = Fintype.card F*(Fintype.card F-1) := by
  have t := arc_tallies (arc_conic ht) univ
  rw [first_moment,univ_inter,odd_conic_card ht,conic_size,card_univ,pg_card] at t
  unfold emptyLines
  have := Fintype.one_lt_card (α:=F)
  have h : Fintype.card F-1+1=Fintype.card F := by omega
  nlinarith

end Larger

end OddSecants
