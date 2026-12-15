import TinyTriples

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

/-- With no restriction on the odd order, a minimizer can be reduced to
an arc by deleting a point, except possibly a partition into three triples
in order seven. -/
theorem dichotomy (h : Opt S) : Hub S ∨ Split S := by
  by_cases hq : 11 ≤ Fintype.card F
  · exact .inl (equality_hub h.1 hq S h.2.1 h.2.2)
  obtain ⟨k,hk⟩ := h.1
  have q9 : Fintype.card F ≤ 9 := by omega
  have z := h.budget.1
  have q3 := odd_order h.1
  have s : (heavy S).card ≠ 0 := by
    intro hz
    have b := h.sum
    rw [card_eq_zero.mp hz,sum_empty] at b
    omega
  rcases (show (heavy S).card = 1 ∨ (heavy S).card = 2 ∨ (heavy S).card = 3 ∨
      (heavy S).card = 4 by omega) with u|u|u|u
  · obtain ⟨_,e⟩ := card_eq_one.mp u
    exact .inl (one_heavy h q9 e)
  · obtain ⟨_,_,ne,w⟩ := card_eq_two.mp u
    exact .inl (two_heavy h q9 ne w)
  · obtain ⟨_,_,_,ac,ad,cd,w⟩ := card_eq_three.mp u
    exact three_heavy h q9 ac ad cd w
  exact .inl (all_triples_hub h (by omega) (h.budget.2.mp (by omega)))

end Small

end OddSecants
