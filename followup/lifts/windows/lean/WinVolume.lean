import WinOK
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! An elementary pruning argument for integer vectors.
An extra copy of every standard basis column is always available. -/
open Matrix
variable {I Ω : Type*} [Fintype I] [DecidableEq I]

def readout (b : I → ℝ) (v : I → ℤ) : ℝ := ∑ i, b i * v i

def source (v : Ω → I → ℤ) : Ω ⊕ I → I → ℤ
  := Sum.elim v (fun j i => if i = j then 1 else 0)

def matrixOf (v : Ω → I → ℤ) (f : I → Ω ⊕ I) : Matrix I I ℤ :=
  Matrix.of fun i j => source v (f j) i

def volume (v : Ω → I → ℤ) (f : I → Ω ⊕ I) : ℝ :=
  |((matrixOf v f).det : ℝ)|

def pay (Q : ℝ) : Ω ⊕ I → ℝ
  | .inl _ => Q
  | .inr _ => 1

def factor (Q : ℝ) (f : I → Ω ⊕ I) : ℝ :=
  ∏ j, pay Q (f j)

def score (v : Ω → I → ℤ) (Q : ℝ) (f : I → Ω ⊕ I) : ℝ :=
  factor Q f * volume v f

def allowed (T : Finset Ω) (f : I → Ω ⊕ I) : Prop :=
  ∀ j w, f j = .inl w → w ∈ T

def detBound (r : ℕ) (M : ℝ) : ℝ := r.factorial * M ^ r

theorem cramer_linear (B : Matrix I I ℤ) (x : I → ℤ) (b : I → ℝ) :
    readout b x * (B.det : ℝ) =
      ∑ j, readout b (fun i => B i j) * ((B.updateCol j x).det : ℝ) := by
  have he (i : I) : (x i : ℝ) * (B.det : ℝ) =
      ∑ j, (B i j : ℝ) * ((B.updateCol j x).det : ℝ) := by
    have h := congrFun (mulVec_cramer B x) i
    simp only [mulVec, dotProduct, cramer_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_comm, ← Int.cast_mul, ← h, Int.cast_sum]
    simp only [Int.cast_mul]
  unfold readout
  rw [sum_mul]
  simp only [mul_assoc, he, mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

omit [Fintype I] in
theorem exchange (v : Ω → I → ℤ) (f : I → Ω ⊕ I) (w : Ω) (j : I) :
    matrixOf v (Function.update f j (.inl w)) = (matrixOf v f).updateCol j (v w) := by
  ext a k
  by_cases h : k = j
  · subst k
    simp [matrixOf, updateCol_apply, source]
  · simp [matrixOf, updateCol_apply, Function.update_of_ne h, h]

theorem compare_volume (v : Ω → I → ℤ) (f : I → Ω ⊕ I) (w : Ω) (b : I → ℝ) :
    |readout b (v w)| * volume v f ≤
      ∑ j, |readout b (source v (f j))| *
           volume v (Function.update f j (.inl w)) := by
  unfold volume
  rw [← abs_mul, cramer_linear]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  rw [abs_mul, exchange]
  rfl

theorem bounded_volume (v : Ω → I → ℤ) (f : I → Ω ⊕ I)
    {M : ℝ} (hm : 1 ≤ M) (hv : ∀ w i, |(v w i : ℝ)| ≤ M) :
    volume v f ≤ detBound (Fintype.card I) M := by
  have hM : 0 ≤ M := by linarith
  have hb (j i : I) : |(matrixOf v f i j : ℝ)| ≤ M := by
    change |(source v (f j) i : ℝ)| ≤ M
    cases f j with
    | inl w => exact hv w i
    | inr k =>
      change |((if i = k then 1 else 0 : ℤ) : ℝ)| ≤ M
      split
      · simpa using hm
      · simpa using hM
  unfold volume
  rw [det_apply', Int.cast_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b := ∑ _ : Equiv.Perm I, M ^ Fintype.card I)
  · apply sum_le_sum
    intro σ _
    rw [Int.cast_mul, abs_mul]
    have sign1 : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]
    rw [Int.cast_id, sign1, one_mul, Int.cast_prod, abs_prod]
    apply le_trans (prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hb i (σ i)))
    simp
  · simp [detBound, Fintype.card_perm]

theorem volume_gap (v : Ω → I → ℤ) (f : I → Ω ⊕ I) (h : volume v f ≠ 0) :
    1 ≤ volume v f := by
  have hn : (matrixOf v f).det ≠ 0 := by
    intro hz
    apply h
    simp [volume, hz]
  unfold volume
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

end Bundles
end Reveal
