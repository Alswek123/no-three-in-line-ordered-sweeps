import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open Polynomial Finset
noncomputable section
namespace ArcLift
variable {K : Type} [Field K]

/-! Divided differences for polynomial data on the dual lines of an arc.
The coefficient of degree k is prescribed by a monic polynomial of degree k. -/

def slope (y : K → K) (i j : K) : K := (y i - y j) / (i-j)

def Simple (y : K → K) (S : Finset K) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
    slope y i j ≠ slope y i k

lemma slope_mul (y : K → K) {i j : K} (h : i ≠ j) :
    slope y i j * (i-j) = y i - y j :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h)

lemma slope_flip (y : K → K) (i j : K) :
    slope y j i = slope y i j := by
  unfold slope
  rw [← neg_sub (y i) (y j), ← neg_sub i j, neg_div_neg_eq]

lemma congruent (y : K → K) {i j a : K} (hi : i ≠ a) (hj : j ≠ a) (h : i ≠ j) :
    (slope y i j - slope y i a) * (i-a) =
    (slope y i j - slope y j a) * (j-a) := by
  rw [sub_mul, sub_mul, slope_mul y hi, slope_mul y hj]
  linear_combination slope_mul y h

def cut (f : K[X]) (s : K) : K[X] := f /ₘ (X - C s)

lemma cut_eq (f : K[X]) (s : K) (h : eval s f = 0) :
    cut f s * (X - C s) = f := by
  have hd : X - C s ∣ f := dvd_iff_isRoot.mpr h
  have e := modByMonic_add_div f (monic_X_sub_C s)
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_sub_C s)).mpr hd, zero_add] at e
  exact (mul_comm _ _).trans e

lemma cut_le {f : K[X]} (s : K) {k : ℕ} (h : f.natDegree ≤ k+1) :
    (cut f s).natDegree ≤ k := by
  rw [cut, natDegree_divByMonic _ (monic_X_sub_C s), natDegree_X_sub_C]
  omega

lemma cut_top {f : K[X]} {s : K} {k : ℕ} (h : f.natDegree ≤ k+1)
    (hz : eval s f = 0) : (cut f s).coeff k = f.coeff (k+1) := by
  have hh := congrArg (fun p : K[X] => p.coeff (k+1)) (cut_eq f s hz)
  dsimp only at hh
  rw [coeff_mul_X_sub_C, coeff_eq_zero_of_natDegree_lt
    (Nat.lt_succ_of_le (cut_le s h)), zero_mul, sub_zero] at hh
  exact hh

lemma cut_eval {f : K[X]} {s : K} (t : K) (hz : eval s f = 0) :
    eval t (cut f s) * (t-s) = eval t f := by
  have hh := congrArg (eval t) (cut_eq f s hz)
  simpa only [eval_mul, eval_sub, eval_X, eval_C] using hh

variable [DecidableEq K]

/-- No more than k lines can carry a zero on a transversal which meets them
at distinct points. The top coefficients are matched at infinity. -/
theorem descent (y : K → K) (s : K) (k : ℕ) (S : Finset K)
    (H : K[X]) (F : K → K[X])
    (simple : Simple y S)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≠ slope y i j)
    (hdeg : H.natDegree ≤ k) (hm : H.coeff k = 1)
    (deg : ∀ i ∈ S, (F i).natDegree ≤ k)
    (top : ∀ i ∈ S, (F i).coeff k = eval i H)
    (van : ∀ i ∈ S, eval s (F i) = 0)
    (glue : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      eval (slope y i j) (F i) = eval (slope y i j) (F j)) : S.card ≤ k := by
  induction k generalizing S H F with
  | zero =>
    by_contra! bad
    obtain ⟨a,ha⟩ := card_pos.mp bad
    have h := van a ha
    rw [eq_C_of_natDegree_le_zero (deg a ha), eval_C, top a ha,
      eq_C_of_natDegree_le_zero hdeg, eval_C, hm] at h
    exact one_ne_zero h
  | succ k ih =>
    by_cases empty : S = ∅
    · simp [empty]
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let P := H - C (eval a H)
    let G := cut P a
    let R := fun i => F i - F a
    let U := fun i => cut (R i) (slope y i a) * C (i-a)⁻¹
    have gp : eval a P = 0 := by simp [P]
    have pd : P.natDegree ≤ k+1 :=
      (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
    have rd (i) (hi : i ∈ S) : (R i).natDegree ≤ k+1 :=
      (natDegree_sub_le _ _).trans (max_le (deg i hi) (deg a ha))
    have rz (i) (hi : i ∈ S.erase a) : eval (slope y i a) (R i) = 0 := by
      obtain ⟨hne,his⟩ := mem_erase.mp hi
      exact (eval_sub _ _ _).trans (sub_eq_zero.mpr (glue i his a ha hne))
    have ue (i) (hi : i ∈ S.erase a) (t : K) :
        eval t (U i) * ((t-slope y i a)*(i-a)) = eval t (F i) - eval t (F a) := by
      have hne := sub_ne_zero.mpr (mem_erase.mp hi).1
      dsimp only [U]
      rw [eval_mul,eval_C,mul_mul_mul_comm,inv_mul_cancel₀ hne,mul_one,
        cut_eval t (rz i hi)]
      exact eval_sub _ _ _
    suffices (S.erase a).card ≤ k by
      rw [← card_erase_add_one ha]
      omega
    apply ih (S.erase a) G U
    · exact fun i hi j hj b hb => simple i (mem_of_mem_erase hi)
        j (mem_of_mem_erase hj) b (mem_of_mem_erase hb)
    · exact fun i hi j hj => sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
    · exact cut_le a pd
    · rw [show G = cut P a from rfl,cut_top pd gp]
      simp [P,hm,coeff_sub]
    · intro i hi
      exact (natDegree_mul_C_le _ _).trans (cut_le _ (rd i (mem_of_mem_erase hi)))
    · intro i hi
      have hi' := mem_of_mem_erase hi
      have hne := sub_ne_zero.mpr (mem_erase.mp hi).1
      have pval : eval i G * (i-a) = eval i H - eval a H :=
        (cut_eval i gp).trans (by simp [P])
      dsimp only [U]
      rw [coeff_mul_C,cut_top (rd i hi') (rz i hi)]
      dsimp only [R]
      rw [coeff_sub,top i hi',top a ha,← pval,mul_inv_cancel_right₀ hne]
    · intro i hi
      obtain ⟨hne,his⟩ := mem_erase.mp hi
      apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr (sep i his a ha hne))
        (sub_ne_zero.mpr hne))
      rw [ue i hi, van i his, van a ha, sub_zero, zero_mul]
    · intro i hi j hj ne
      obtain ⟨ni,si⟩ := mem_erase.mp hi
      obtain ⟨nj,sj⟩ := mem_erase.mp hj
      apply mul_right_cancel₀ (mul_ne_zero
        (sub_ne_zero.mpr (simple i si j sj a ha ne ni nj)) (sub_ne_zero.mpr ni))
      rw [ue i hi,congruent y ni nj ne,ue j hj,glue i si j sj ne]

end ArcLift
