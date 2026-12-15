import TinyNine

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

def penalty (j : ℕ) := par j + j^2 - 2*j

theorem penalty_sum (sz : S.card = Fintype.card F+2)
    (eq : (oddSecants S).card = 2*Fintype.card F-2) :
    ∑ l ∈ heavy S, penalty (multiplicity S l) = 2*Fintype.card F-2 := by
  have u : ∑ l ∈ heavy S, penalty (multiplicity S l) =
      ∑ l, penalty (multiplicity S l) := by
    rw [heavy,sum_filter]
    refine sum_congr rfl (fun l _ => ?_)
    split
    · rfl
    rename_i hu
    rcases (show multiplicity S l = 0 ∨ multiplicity S l = 1 ∨ multiplicity S l = 2 by omega)
      with e|e|e <;> rw [e] <;> decide
  rw [u]
  have b : (∑ l, penalty (multiplicity S l)) + ∑ l, 2 * multiplicity S l =
      ∑ l, (par (multiplicity S l) + (multiplicity S l)^2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => Nat.sub_add_cancel (arc_line _).1
  rw [← mul_sum,first_moment,sum_add_distrib,omega_sum,second_moment,sz,eq] at b
  nlinarith

theorem costs {j : ℕ} (h : 3 ≤ j) :
    4 ≤ penalty j ∧ (penalty j = 4 ↔ j=3) ∧
    (j=3 ∨ j=4 ∨ j=5 ∨ 24 ≤ penalty j) := by
  by_cases e : j ≤ 5
  · rcases (show j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl <;> decide
  have : 24 ≤ penalty j := by
    unfold penalty
    apply Nat.le_sub_of_add_le
    nlinarith [Nat.zero_le (par j)]
  omega

def Opt (S : Finset (PG F)) :=
  Odd (Fintype.card F) ∧ S.card = Fintype.card F+2 ∧ (oddSecants S).card = 2*Fintype.card F-2

def Hub (S : Finset (PG F)) :=
  ∃ p ∈ S, ∀ l, 3 ≤ multiplicity S l → multiplicity S l = 3 ∧ Inc l p

def Split (S : Finset (PG F)) :=
  Fintype.card F = 7 ∧ ∃ a b c : PG F, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ heavy S = {a,b,c} ∧
    multiplicity S a = 3 ∧ multiplicity S b = 3 ∧ multiplicity S c = 3 ∧
    Disjoint (pts S a) (pts S b) ∧ Disjoint (pts S a) (pts S c) ∧ Disjoint (pts S b) (pts S c)

theorem Opt.clean (h : Opt S) : (cleaners S).card ≤ 2 := cleaners_le (odd_char h.1) h.2.1
theorem Opt.sum (h : Opt S) : ∑ l ∈ heavy S, penalty (multiplicity S l) = 2*Fintype.card F-2 :=
  penalty_sum h.2.1 h.2.2

theorem Opt.budget (h : Opt S) :
    4*(heavy S).card ≤ 2*Fintype.card F-2 ∧
    (4*(heavy S).card = 2*Fintype.card F-2 ↔ ∀ l ∈ heavy S, multiplicity S l = 3) := by
  rw [← h.sum,show 4*(heavy S).card = ∑ _ ∈ heavy S, (4:ℕ) by simp [mul_comm]]
  have d := fun l (hl : l ∈ heavy S) => (costs (heavy_mem.mp hl)).1
  refine ⟨sum_le_sum d,?_⟩
  rw [sum_eq_sum_iff_of_le d]
  exact forall_congr' fun l => forall_congr' fun hl =>
    (eq_comm.trans (costs (heavy_mem.mp hl)).2.1)

end Small

end OddSecants
