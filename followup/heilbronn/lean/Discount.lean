import Book
namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V]

variable {J : Type}

def debit (S : Finset J) (C : J → Prop) (p : ℝ) :=
  ∑ u ∈ S.offDiag, if C u.1 ∧ C u.2 then fee p else 0

lemma debit_pos (S : Finset J) (C : J → Prop) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/20) :
    0 ≤ debit S C p := by
  apply sum_nonneg
  intro j _
  split
  · exact hp.trans (fee_bounds hp hu).1
  · exact le_rfl

lemma debit_eq (S : Finset J) (C : J → Prop) (p : ℝ) :
    debit S C p = ((S.filter C).offDiag.card : ℝ) * fee p := by
  have h : S.offDiag.filter (fun u => C u.1 ∧ C u.2) = (S.filter C).offDiag := by
    ext u
    simp only [mem_filter, mem_offDiag]
    tauto
  rw [debit, ← sum_filter, h, sum_const, nsmul_eq_mul]

lemma fac_drift (S : Finset J) (C : J → Prop) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/20) :
    p * (∏ j ∈ S, Book.fac p true (C j)) + (1-p) * (∏ j ∈ S, Book.fac p false (C j)) ≤
    Real.exp (debit S C p) := by
  have fp := hp.trans (fee_bounds hp hu).1
  by_cases h : ∃ j ∈ S, C j
  · obtain ⟨j,hj,hc⟩ := h
    have e : (∏ j ∈ S, Book.fac p true (C j)) = 0 :=
      prod_eq_zero hj (by simp [Book.fac,hc])
    have f : (∏ j ∈ S, Book.fac p false (C j)) =
        Real.exp (((S.filter C).card : ℝ) * fee p) := by
      rw [Real.exp_nat_mul, ← prod_const, prod_filter]
      simp [Book.fac]
    have g : 1-p = Real.exp (-fee p) := by
      rw [Real.exp_neg, exp_fee (by linarith : p < 1), inv_inv]
    rw [e, mul_zero, zero_add, f, g, ← Real.exp_add, debit_eq, Real.exp_le_exp]
    have cp : 0 < (S.filter C).card := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj,hc⟩⟩
    have aux : (S.filter C).card ≤ (S.filter C).offDiag.card + 1 := by
      rw [offDiag_card]
      have h₁ := Nat.mul_le_mul_left ((S.filter C).card - 1) (show 1 ≤ (S.filter C).card from cp)
      rw [mul_one, Nat.sub_mul, one_mul] at h₁
      omega
    have aux' : ((S.filter C).card : ℝ) ≤ ((S.filter C).offDiag.card : ℝ) + 1 := by exact_mod_cast aux
    linarith only [mul_le_mul_of_nonneg_right aux' fp]
  · push_neg at h
    have f (b : Bool) : (∏ j ∈ S, Book.fac p b (C j)) = 1 :=
      prod_eq_one fun j hj => by simp [Book.fac,h j hj]
    rw [f,f,mul_one,mul_one,add_sub_cancel]
    exact Real.one_le_exp (debit_pos _ _ hp hu)

end
end Heil
