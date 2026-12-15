import TripleMoments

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

theorem triple_line (j : ℕ) :
    par j + j^2 ≤ 4*j.choose 3 + 2*j ∧
    (par j + j^2 = 4*j.choose 3 + 2*j ↔ j ≤ 3) := by
  by_cases h : j ≤ 3
  · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨n,rfl⟩ : ∃ n, j = n+4 := ⟨j-4,by omega⟩
  have t : 6 * (n+4).choose 3 = (n+4)*(n+3)*(n+2) := by
    have a := Nat.succ_mul_choose_eq (n+3) 2
    have b := Nat.succ_mul_choose_eq (n+2) 1
    rw [Nat.choose_one_right] at b
    simp only [Nat.succ_eq_add_one] at a b
    nlinarith [congrArg (fun x => (n+4)*x) b]
  have p : par (n+4) ≤ 1 := by unfold par;split <;> omega
  have g : par (n+4) + (n+4)^2 < 4*(n+4).choose 3 + 2*(n+4) := by
    nlinarith [Nat.zero_le (n^3)]
  exact ⟨g.le,iff_of_false g.ne h⟩

theorem triple_global (S : Finset (PG F)) :
    (oddSecants S).card + S.card*(S.card+Fintype.card F) ≤
       4*triples S + 2*(S.card*(Fintype.card F+1)) ∧
    ((oddSecants S).card + S.card*(S.card+Fintype.card F) =
       4*triples S + 2*(S.card*(Fintype.card F+1)) ↔ ∀ l,multiplicity S l ≤ 3) := by
  rw [← omega_sum,← second_moment,← first_moment,triples,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  have h := fun l (_ : l ∈ (univ : Finset (PG F))) => (triple_line (multiplicity S l)).1
  refine ⟨sum_le_sum h,?_⟩
  rw [sum_eq_sum_iff_of_le h]
  simp only [(triple_line _).2,mem_univ,true_implies]

theorem triple_low {a : ℕ} (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card = Fintype.card F+1+a)
    (lo : target a (Fintype.card F) ≤ (oddSecants S).card) :
    a*(Fintype.card F-1) ≤ 2*triples S := by
  have hq := odd_order h
  have t := (triple_global S).1
  have d : Fintype.card F-1+1=Fintype.card F := by omega
  rw [sz] at t
  rw [target,Nat.sub_le_iff_le_add] at lo
  nlinarith

end Larger

end OddSecants
