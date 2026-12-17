import CyclicProblem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
open Polynomial Finset Module
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000

abbrev Vec (F : Type*) := F × F × F
variable {F ι : Type*} [Field F]

/-- None denotes the vertical direction, some m the direction of slope m. -/
def intercept (t : Option F) (p : F × F) : F :=
  match t with
  | none => p.1
  | some m => p.2 - m*p.1

theorem shared_direction (p r : F × F) : ∃ t, intercept t p = intercept t r := by
  by_cases h : p.1 = r.1
  · exact ⟨none,h⟩
  refine ⟨some ((p.2-r.2)/(p.1-r.1)),?_⟩
  simp only [intercept]
  have e := div_mul_cancel₀ (p.2-r.2) (sub_ne_zero.mpr h)
  linear_combination -e

variable [Fintype F] [Fintype ι]

theorem odd_order (h : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  obtain ⟨k,hk⟩ := h
  have := Fintype.one_lt_card (α := F)
  omega

theorem odd_char (h : Odd (Fintype.card F)) : (2:F) ≠ 0 := by
  have z := Equiv.sum_comp (Equiv.addRight (1:F)) (fun x : F => x)
  change (∑ x : F, (x + 1)) = ∑ x : F,x at z
  rw [sum_add_distrib,add_eq_left,sum_const,card_univ,nsmul_eq_mul,mul_one] at z
  obtain ⟨k,hk⟩ := h
  intro e
  rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,e,zero_mul,zero_add] at z
  exact one_ne_zero z

abbrev AffLine (F : Type*) := Option F × F

def affThrough (v : ι → F × F) (l : AffLine F) :=
  univ.filter fun i => intercept l.1 (v i) = l.2

end CyclicTriples
