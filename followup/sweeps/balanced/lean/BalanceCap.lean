import BalanceTrial

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000


/-- The short line has remaining capacity k = 2 or 1. After a trial the
    compensated sum increases by p/F, whether it succeeds or fails. -/
theorem short_update {k f s p x : ℚ} (hk : 0 < k) (hf : 0 < f)
    (he : f*(2-s) = k) (hp : p < k) :
    (f * ((1-x/k)/(1-p/k))) * (2-(s+p/f)) = k-x := by
  have h : 0 < 1-p/k := sub_pos.mpr ((div_lt_iff₀ hk).mpr (by simpa))
  have u : f*(2-(s+p/f)) = k-p := by
    rw [show 2-(s+p/f) = (2-s)-p/f by ring,mul_sub,he,mul_div_cancel₀ _ hf.ne']
  calc
    _ = (f*(2-(s+p/f))) * ((1-x/k)/(1-p/k)) := by ring
    _ = _ := by
      rw [u,← mul_div_assoc]
      apply (div_eq_iff h.ne').mpr
      field_simp
      ring

theorem long_update {f p : ℚ} (hf : 0 < f) (hp : p < 1) :
    1/(f/(1-p)) = 1/f-p/f := by
  have h : 0 < 1-p := by linarith
  field_simp

theorem short_safe {f s k δ : ℚ} (he : f*(2-s) = k) (hs : 0 ≤ s)
    (hδ : 0 < δ) (hl : s ≤ 2-δ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    1/2 ≤ f ∧ f ≤ 2/δ := by
  have hp : 0 < f := by nlinarith
  constructor
  · nlinarith
  · exact (le_div_iff₀ hδ).mpr (by nlinarith)

theorem long_safe {f s : ℚ} (hf : 0 < f)
    (h : 1-s ≤ 1/f) (h' : 1/f ≤ 1) (hs : s ≤ 1/2) :
    1 ≤ f ∧ f ≤ 2 := by
  obtain hu := (le_div_iff₀ hf).mp h
  obtain hl := (div_le_iff₀ hf).mp h'
  constructor <;> nlinarith

theorem short_factor {p : ℚ} (hp : 0 ≤ p) (hl : p ≤ 1/2) :
    (1-p/2)^3 ≤ 1-p := by
  have t : 0 ≤ p*(4-6*p+p^2) := mul_nonneg hp (by nlinarith)
  linarith

theorem linear_budget {ι : Type} (s : Finset ι) (p : ι → ℚ)
    (h : ∀ i ∈ s, 0 ≤ p i) (h' : ∀ i ∈ s, p i ≤ 1) :
    1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1-p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs : ∀ i ∈ s, 0 ≤ p i := fun i hi => h i (mem_insert_of_mem hi)
    have hl : ∀ i ∈ s, p i ≤ 1 := fun i hi => h' i (mem_insert_of_mem hi)
    have px := h x (mem_insert_self _ _)
    have ux := h' x (mem_insert_self _ _)
    rw [sum_insert hx,prod_insert hx]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hs hl) (sub_nonneg.mpr ux))
    linarith [mul_nonneg px (sum_nonneg hs)]

theorem floor_mark {a w p δ u : ℚ}
    (hp : 0 < p) (h : p ≤ a*w) (h' : a*w ≤ p+δ)
    (he : δ ≤ p) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u ≤ a*(w*u/p) ∧ a*(w*u/p) ≤ 2 := by
  rw [← mul_div_assoc,← mul_assoc]
  exact ⟨(le_div_iff₀ hp).mpr (by nlinarith),
    (div_le_iff₀ hp).mpr (by nlinarith)⟩

end Balance
