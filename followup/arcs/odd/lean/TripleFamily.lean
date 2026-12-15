import TripleGreedy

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

theorem greedy (ht : (2:F) ≠ 0) {a : ℕ} (ha : (a-1)*2^a < Fintype.card F)
    (j : ℕ) (hj : j ≤ a) :
    ∃ R A : Finset (PG F), Pool R A ∧ R.card = j ∧
      Fintype.card F*(Fintype.card F+1) ≤ 2^(j+1)*(A.card+j*(Fintype.card F+1)) := by
  let q := Fintype.card F
  induction j with
  | zero =>
    refine ⟨∅,exterior F,⟨⟨empty_subset _,?_,?_⟩,Subset.refl _,?_,?_⟩,rfl,?_⟩
    · simp
    · simp [Arc,multiplicity]
    · simp
    · simp [multiplicity]
    · simpa using (ext_count ht).symm.le
  | succ j ih =>
    obtain ⟨R,A,h,hR,e⟩ := ih (by omega)
    have ne : A.Nonempty := by
      have h1 : j*2^(j+1) < q :=
        (Nat.mul_le_mul (show j ≤ a-1 by omega) (Nat.pow_le_pow_right (by decide) hj)).trans_lt ha
      by_contra nh
      rw [not_nonempty_iff_eq_empty.mp nh,card_empty,zero_add] at e
      apply (not_le_of_gt (Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos q)))
      rw [mul_comm j,mul_assoc]
      exact e
    obtain ⟨R',B,h',r,v⟩ := h.step ht ne
    rw [hR] at v r
    refine ⟨R',B,h',r,e.trans ?_⟩
    rw [pow_succ _ (j+1),mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith

theorem family_exists (ht : (2:F) ≠ 0) {a : ℕ} (ha : (a-1)*2^a < Fintype.card F) :
    ∃ R : Finset (PG F), Family R ∧ R.card = a := by
  obtain ⟨R,_,h,r,_⟩ := greedy ht ha a le_rfl
  exact ⟨R,h.family,r⟩

end Larger

end OddSecants
