import WinPrune

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Transfer a lower bound across an exceptional family of outcomes.
This lemma can be used again for each product of affine constraints. -/

variable {I Ω : Type*} [Fintype I] {v : Ω → I → ℤ}
    {p : Ω → ℝ} {T : Finset Ω} {K : ℝ}

theorem Stable.control (h : Stable v p K T)
    {f : Ω → ℝ} (b : I → ℝ) (he : ∀ w ∈ T, readout b (v w) = f w)
    (hf : ∀ w ∈ T, 0 ≤ f w) :
    ∀ w ∈ T, f w ≤ K * ∑ u ∈ T, p u * f u := by
  intro w hw
  have e : ∀ u ∈ T, |readout b (v u)| = f u := by
    intro u hu
    rw [he _ hu, abs_of_nonneg (hf _ hu)]
  have h0 := h b w hw
  rw [e w hw] at h0
  convert h0 using 2
  exact sum_congr rfl (fun u hu => congrArg (p u * ·) (e u hu).symm)

theorem protected_sum (hp : ∀ w, 0 ≤ p w)
    {f g : Ω → ℝ} (hf : ∀ w ∈ T, 0 ≤ f w)
    (hc : ∀ w ∈ T, f w ≤ K * ∑ u ∈ T, p u * f u)
    (bad : Ω → Prop) [DecidablePred bad]
    {R L : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hg : ∀ w ∈ T, ¬ bad w → L * f w ≤ g w)
    (ha : ∀ w ∈ T, -R * f w ≤ g w)
    (small : (L+R) * K * (∑ w ∈ T.filter bad, p w) ≤ L) :
    0 ≤ ∑ w ∈ T, p w * g w := by
  let z := ∑ u ∈ T, p u * f u
  have hz : 0 ≤ z := sum_nonneg fun u hu => mul_nonneg (hp u) (hf u hu)
  let d := fun w => if bad w then (L+R) * K * p w * z else 0
  have hs : (∑ w ∈ T, d w) ≤ L*z := by
    unfold d
    rw [← sum_filter, ← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right small hz
  have hstep (w) (hw : w ∈ T) : L * (p w * f w) - d w ≤ p w * g w := by
    unfold d
    by_cases hb : bad w
    · rw [if_pos hb]
      have hu : (L+R) * p w * f w ≤ (L+R) * p w * (K*z) :=
        mul_le_mul_of_nonneg_left (hc w hw) (mul_nonneg (add_nonneg hl hr) (hp w))
      have hv := mul_le_mul_of_nonneg_left (ha w hw) (hp w)
      linarith
    · rw [if_neg hb, sub_zero, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hg w hw hb) (hp w)
  have hh := sum_le_sum hstep
  rw [sum_sub_distrib, ← mul_sum] at hh
  exact (sub_nonneg.mpr hs).trans hh

theorem Stable.protect (h : Stable v p K T) (hp : ∀ w, 0 ≤ p w)
    {f g : Ω → ℝ} (b : I → ℝ) (he : ∀ w ∈ T, readout b (v w) = f w)
    (hf : ∀ w ∈ T, 0 ≤ f w)
    (bad : Ω → Prop) [DecidablePred bad]
    {R L : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hg : ∀ w ∈ T, ¬ bad w → L * f w ≤ g w)
    (ha : ∀ w ∈ T, -R * f w ≤ g w)
    (small : (L+R) * K * (∑ w ∈ T.filter bad, p w) ≤ L) :
    0 ≤ ∑ w ∈ T, p w * g w :=
  protected_sum hp hf (h.control b he hf) bad hr hl hg ha small

end Bundles
end Reveal
