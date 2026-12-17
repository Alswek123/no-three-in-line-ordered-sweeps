import DiamondClip

open Finset
noncomputable section
namespace Reveal
namespace Diamond

/-! The finite estimates used to pass from a short support and
from uniform arithmetic progressions to just one direction. -/
variable {I : Type}

theorem cubic_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*y^2*x - 2*y^3 ≤ x^3 := by
  linarith only [mul_nonneg (show 0 ≤ x+2*y by positivity) (sq_nonneg (x-y))]

theorem short_support (s : Finset I) (q : I → ℝ)
    (hn : 0 < s.card) (hq : ∀ i ∈ s, 0 ≤ q i) :
    (∑ i ∈ s, q i)^3/(s.card:ℝ)^2 ≤ ∑ i ∈ s, (q i)^3 := by
  let M := ∑ i ∈ s, q i
  let k := (s.card:ℝ)
  have hk : 0 < k := by unfold k; exact_mod_cast hn
  have hM : 0 ≤ M := sum_nonneg hq
  have h := sum_le_sum (s:=s) fun i hi => cubic_tangent (hq i hi) (div_nonneg hM hk.le)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  exact le_trans (le_of_eq (show M^3/k^2 = 3*(M/k)^2*M - k*(2*(M/k)^3) by
    field_simp
    ring)) h

theorem residue_group (s : Finset I) (a : I → ℝ)
    {u d T : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, a i ≤ u+d)
    (h : ∑ i ∈ s, a i ≤ T) :
    (∑ i ∈ s, (a i)^3) ≤ u^2*(∑ i ∈ s, a i) + T*(2*u*d+d^2) := by
  have h₁ := sum_le_sum (s:=s) fun i hi =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha i hi) (hl i hi) 2) (ha i hi)
  simp only [← sum_mul,show ∀ x : ℝ, x*x^2 = x^3 by intros;ring] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*u*d+d^2 by positivity)
  linarith

theorem unit_error {a u m w : ℝ} (ha : 0 ≤ a)
    (hl : a ≤ u) (hm : 0 ≤ m) (hw : a^3 - 3*m*a^2 ≤ w) :
    a^3 - 3*m*u*a ≤ w := by
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl ha) hm
  linarith only [h,hw]

end Diamond
end Reveal
