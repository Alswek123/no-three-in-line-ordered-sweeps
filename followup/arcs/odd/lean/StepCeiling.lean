import StepContact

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

theorem pencil_line {m n : ℕ} (hm : m ≤ n) (he : Even n) :
    m^2 + (n-1)*par m ≤ n*m ∧
    (m^2 + (n-1)*par m = n*m ↔ m ≤ 1 ∨ n ≤ m+1) := by
  rw [Nat.even_iff] at he
  unfold par
  simp only [Nat.odd_iff]
  split
  next h =>
    rw [mul_one]
    have a : n-1+1=n := by omega
    have b : (m-1)+1=m := by omega
    have c : m+1 ≤ n := by omega
    by_cases d : m ≤ 1 ∨ n ≤ m+1
    · rcases d with d|d
      · rw [show m=1 by omega]
        exact ⟨by nlinarith,iff_of_true (by nlinarith) (by omega)⟩
      exact ⟨by nlinarith,iff_of_true (by nlinarith) (by omega)⟩
    have t : m^2+(n-1)<n*m := by
      nlinarith [Nat.mul_le_mul_left m (show m+2 ≤ n by omega),
        Nat.mul_le_mul (show 2 ≤ m by omega) (show 1 ≤ n-m-1 by omega),
        Nat.mul_le_mul_right (n-m-1) (show 2 ≤ m by omega),
        show n-m-1+m+1=n by omega,show 2 ≤ m by omega]
    exact ⟨t.le,iff_of_false t.ne d⟩
  next h =>
    rw [mul_zero,add_zero]
    refine ⟨by nlinarith,?_⟩
    constructor
    · intro t
      by_contra! bad
      nlinarith
    rintro (e|e)
    · rw [show m=0 by omega]
      simp
    rw [show m=n by omega,sq]

theorem pencil_bound (S : Finset (PG F)) (he : Even S.card) (h : 2 ≤ S.card) :
    (oddSecants S).card ≤ S.card*Fintype.card F ∧
    ((oddSecants S).card = S.card*Fintype.card F ↔
      ∀ l : PG F,multiplicity S l ≤ 1 ∨ S.card ≤ multiplicity S l+1) := by
  have m (l : PG F) : multiplicity S l ≤ S.card := by
    rw [as_inter]
    exact card_le_card inter_subset_left
  have g := fun l (_ : l ∈ (univ : Finset (PG F))) => (pencil_line (m l) he).1
  have z := sum_le_sum g
  have e := sum_eq_sum_iff_of_le g
  simp only [sum_add_distrib,← mul_sum,omega_sum,first_moment,second_moment,mem_univ,
    true_implies,(pencil_line (m _) he).2] at z e
  rw [← e]
  have u : S.card-1+1=S.card := by omega
  have l : 0 < S.card-1 := by omega
  have f : S.card*(S.card+Fintype.card F)+(S.card-1)*(S.card*Fintype.card F)=
      S.card*(S.card*(Fintype.card F+1)) := by
    nlinarith [congrArg (fun x : ℕ => x*(S.card*Fintype.card F)) u]
  rw [← f] at z ⊢
  refine ⟨le_of_mul_le_mul_left (Nat.le_of_add_le_add_left z) l,?_⟩
  rw [add_right_inj,mul_right_inj' l.ne']

end Larger.Inverse

end OddSecants
