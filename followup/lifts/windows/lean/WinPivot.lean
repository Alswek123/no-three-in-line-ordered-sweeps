import WinVolume

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! If every surviving genuine column is small on a test and x is large,
some insertion of x at least doubles the determinant score. -/
open Matrix
variable {I Ω : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem pay_range {Q : ℝ} (hq : 1 ≤ Q) (a : Ω ⊕ I) :
    0 < pay Q a ∧ pay Q a ≤ Q := by
  cases a <;> simp [pay,hq]
  linarith

omit [DecidableEq I] in
theorem factor_pos {Q : ℝ} (hq : 1 ≤ Q) (f : I → Ω ⊕ I) : 0 < factor Q f :=
  prod_pos fun i _ => (pay_range hq (f i)).1

theorem score_upper (v : Ω → I → ℤ) {Q M : ℝ} (hq : 1 ≤ Q) (hm : 1 ≤ M)
    (hv : ∀ w i, |(v w i : ℝ)| ≤ M) (f : I → Ω ⊕ I) :
    score v Q f ≤ Q ^ Fintype.card I * detBound (Fintype.card I) M := by
  have hf : factor Q f ≤ Q ^ Fintype.card I := by
    apply le_trans (b:= ∏ _ : I, Q)
    · exact prod_le_prod (fun i _ => (pay_range hq (f i)).1.le)
        (fun i _ => (pay_range hq (f i)).2)
    · simp
  exact mul_le_mul hf (bounded_volume v f hm hv) (abs_nonneg _)
    (le_trans (factor_pos hq f).le hf)

theorem score_start (v : Ω → I → ℤ) (Q : ℝ) : score v Q Sum.inr = 1 := by
  have h : matrixOf v Sum.inr = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rfl
  simp [score, volume, h, factor, pay]

theorem factor_update (Q : ℝ) (f : I → Ω ⊕ I) (j : I) (w : Ω) :
    pay Q (f j) * factor Q (Function.update f j (.inl w)) = Q * factor Q f := by
  unfold factor
  rw [← mul_prod_erase _ (fun i => pay Q (Function.update f j (.inl w) i)) (mem_univ j),
      ← mul_prod_erase _ (fun i => pay Q (f i)) (mem_univ j), Function.update_self]
  have e : ∏ i ∈ univ.erase j, pay Q (Function.update f j (.inl w) i) =
      ∏ i ∈ univ.erase j, pay Q (f i) := by
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [e]
  simp only [pay]
  ring

theorem pivot [Nonempty I] (v : Ω → I → ℤ) (f : I → Ω ⊕ I) (w : Ω) (b : I → ℝ)
    {Q : ℝ} (hq : 1 ≤ Q) (hv : 2 * volume v f ≤ Q)
    (hs : 0 < score v Q f) (hw : 0 < |readout b (v w)|)
    (hf : ∀ j u, f j = .inl u →
      2 * (Fintype.card I : ℝ) * |readout b (v u)| ≤ |readout b (v w)|) :
    ∃ j, 2 * score v Q f ≤ score v Q (Function.update f j (.inl w)) := by
  by_contra! hn
  have hfac := factor_pos hq f
  have hvol : 0 < volume v f := pos_of_mul_pos_right hs hfac.le
  have hrc : (0 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  let g := fun j => |readout b (source v (f j))| *
                     volume v (Function.update f j (.inl w))
  let y := |readout b (v w)| * volume v f
  have hy : 0 < y := mul_pos hw hvol
  have step : ∀ j, (Fintype.card I : ℝ) * g j < y := by
    intro j
    have eq := factor_update Q f j w
    have ht := hn j
    unfold score at ht
    unfold g
    cases hh : f j with
    | inl u =>
      rw [hh] at eq
      simp only [pay] at eq
      have hQ : 0 < Q := by linarith
      have eu := mul_left_cancel₀ hQ.ne' eq
      rw [eu, mul_left_comm (2:ℝ)] at ht
      have hu := lt_of_mul_lt_mul_left ht hfac.le
      change (Fintype.card I : ℝ) * (|readout b (v u)| * _) < _
      by_cases he : |readout b (v u)| = 0
      · simpa [he] using hy
      have hp := (abs_nonneg _).lt_of_ne (Ne.symm he)
      rw [← mul_assoc]
      apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hu (mul_pos hrc hp))
      unfold y
      rw [← mul_assoc, mul_comm _ (2 : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hf j u hh) hvol.le
    | inr k =>
      rw [hh] at eq
      simp only [pay,one_mul] at eq
      by_cases he : volume v (Function.update f j (.inl w)) = 0
      · simpa [he] using hy
      have hp := volume_gap _ _ he
      rw [eq] at ht
      exfalso
      apply not_le_of_gt ht
      calc
        _ = 2 * volume v f * factor Q f := by ring
        _ ≤ Q * factor Q f := mul_le_mul_of_nonneg_right hv hfac.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
  have hsum := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => step i)
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  exact not_le_of_gt hsum (mul_le_mul_of_nonneg_left (compare_volume v f w b) hrc.le)

end Bundles
end Reveal
