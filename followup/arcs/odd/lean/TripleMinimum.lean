import TripleRealize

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

theorem one_or_many {a : ℕ} (ha : 1 ≤ a) (hq : a = 1 ∨ RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card = Fintype.card F+1+a) :
    target a (Fintype.card F) ≤ (oddSecants S).card := by
  rcases hq with rfl|hq
  · have b := projective_lower h S sz
    unfold target
    omega
  exact lower ha hq h S sz

theorem triple_min {a : ℕ} (ha : 1 ≤ a) (hq : a = 1 ∨ RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card = Fintype.card F+1+a) :
    a*(Fintype.card F-1) ≤ 2*triples S :=
  triple_low h S sz (one_or_many ha hq h S sz)

theorem triple_exact {a : ℕ} (ha : 1 ≤ a) (hq : a = 1 ∨ RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card = Fintype.card F+1+a) :
    2*triples S = a*(Fintype.card F-1) ↔
      (oddSecants S).card = target a (Fintype.card F) ∧ ∀ l, multiplicity S l ≤ 3 := by
  have q := odd_order h
  have ht : target a (Fintype.card F) + a*(a+3) = (a+1)*(Fintype.card F+1) := by
    rcases hq with rfl|hq
    · unfold target
      omega
    exact target_eq hq
  have d : Fintype.card F-1+1 = Fintype.card F := by omega
  have e := triple_global S
  rw [sz] at e
  rw [← e.2]
  have lo := one_or_many ha hq h S sz
  constructor
  · intro t
    constructor <;> nlinarith [e.1]
  rintro ⟨t,u⟩
  nlinarith

theorem triple_gap {a : ℕ} (hq : a+2 ≤ Fintype.card F)
    (S : Finset (PG F)) (sz : S.card = Fintype.card F+1+a)
    (t : 2*triples S = a*(Fintype.card F-1)) :
    ∃ l, multiplicity S l = 0 := by
  by_contra! all
  have e : 2 * Fintype.card (PG F) ≤ (∑ l,multiplicity S l) + (oddSecants S).card := by
    rw [oddSecants,card_filter,← sum_add_distrib]
    refine le_trans (b := ∑ _ : PG F,(2:ℕ)) (by simp [mul_comm]) ?_
    apply sum_le_sum
    intro l _
    have pos := all l
    by_cases h : multiplicity S l = 1
    · simp [h]
    omega
  rw [pg_card,first_moment,sz] at e
  have b := (triple_global S).1
  rw [sz] at b
  have d : Fintype.card F-1+1 = Fintype.card F := by omega
  nlinarith [sq_nonneg ((Fintype.card F:ℤ) - a - 2)]

end Larger

end OddSecants
