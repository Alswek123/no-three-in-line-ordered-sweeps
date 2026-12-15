import LargeMinimum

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

theorem as_inter (S : Finset (PG F)) (l : PG F) :
    multiplicity S l = (S ∩ linePoints l).card := by
  unfold multiplicity
  congr 1
  ext p
  simp [mem_line]

theorem flags (S L : Finset (PG F)) (f : PG F → ℕ) :
    ∑ l ∈ L, multiplicity S l * f l = ∑ p ∈ S, ∑ l ∈ L ∩ linePoints p, f l := by
  simp_rw [multiplicity,card_filter,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have e : L ∩ linePoints p = L.filter (fun l => Inc l p) := by
    ext l
    rw [mem_inter,mem_line,mem_filter,inc_swap]
  rw [e,sum_filter]
  apply sum_congr rfl
  intro l _
  split <;> simp

theorem flags_count (S L : Finset (PG F)) :
    ∑ l ∈ L, multiplicity S l = ∑ p ∈ S, (L ∩ linePoints p).card := by
  simpa using flags S L (fun _ => 1)

theorem first_moment (S : Finset (PG F)) :
    ∑ l, multiplicity S l = S.card * (Fintype.card F+1) := by
  rw [flags_count]
  simp

theorem pinned (S : Finset (PG F)) (p : PG F) :
    ∑ l ∈ linePoints p, multiplicity S l = S.card + if p ∈ S then Fintype.card F else 0 := by
  rw [flags_count]
  have e (q : PG F) : (linePoints p ∩ linePoints q).card =
      1 + if p=q then Fintype.card F else 0 := by
    by_cases h : p=q
    · simp [h,add_comm]
    rw [lines_inter h,if_neg h,add_zero]
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq]
  simp

theorem second_moment (S : Finset (PG F)) :
    ∑ l, (multiplicity S l)^2 = S.card * (S.card+Fintype.card F) := by
  simp_rw [sq]
  rw [flags]
  simp only [univ_inter,pinned]
  refine Eq.trans (sum_congr rfl (g:=fun _ => S.card+Fintype.card F) ?_) (by simp)
  intro p hp
  rw [if_pos hp]

/-- Unordered collinear triples of distinct points. Every pair of points
determines exactly one line, so no triple can be counted twice. -/
def triples (S : Finset (PG F)) := ∑ l,(multiplicity S l).choose 3

def par (m : ℕ) := if Odd m then 1 else 0

theorem omega_sum (S : Finset (PG F)) :
    ∑ l,par (multiplicity S l) = (oddSecants S).card := by
  simp only [oddSecants,card_filter,par]

end Larger

end OddSecants
