import InfoLoss

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! Cubic support inequalities used twice, for the projection cost
and for the three possible choices of a charged site. -/
variable {A v E Y : ℝ}

theorem support (hA : 0 ≤ A) (hv : 0 ≤ v) :
    3*v^2*A-2*v^3 ≤ A^3 := by
  linarith only [mul_nonneg (add_nonneg hA (show 0 ≤ 2*v by positivity))
    (sq_nonneg (A-v))]

theorem cut_cube (hA : 0 ≤ A) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hY : 0 ≤ Y) (hb : A^3-3*A*E ≤ Y) :
    3*v^2*A-2*v^3-6*v*E ≤ Y := by
  rcases le_total A (2*v) with h | h
  · linarith only [support hA hv,hb,mul_le_mul_of_nonneg_right h hE]
  rcases hA.eq_or_lt with he|ha
  · have e : v = 0 := by linarith
    simpa [e] using hY
  apply le_of_mul_le_mul_left _ ha
  have h1 := mul_le_mul_of_nonneg_left hb hv
  have h2 := mul_le_mul_of_nonneg_right (show v ≤ A by linarith) hY
  linarith only [h1,h2,
    mul_nonneg (mul_nonneg hA hv) (mul_nonneg
      (show 0 ≤ A-2*v by linarith) (show 0 ≤ A-v by linarith)),
    mul_nonneg (mul_nonneg hA hv) hE]

theorem amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3*x*y*z ≤ x^3+y^3+z^3 := by
  linarith only [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (y-z))) (sq_nonneg (z-x)))]

theorem mix_support {ι : Type} (s : Finset ι) (a p : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hp : ∀ i ∈ s, 0 ≤ p i) (hv : 0 ≤ v) :
    3*v^2*(∑ i ∈ s, p i*a i) - 2*v^3*(∑ i ∈ s, p i) ≤
      ∑ i ∈ s, p i*a i^3 := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (support (ha i hi) hv) (hp i hi)]

theorem mix_cube {ι : Type} (s : Finset ι) (a p : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hp : ∀ i ∈ s, 0 ≤ p i)
    {m x : ℝ} (he : ∑ i ∈ s, p i = m)
    (hx : ∑ i ∈ s, p i*a i = m*x) (hn : 0 ≤ x) :
    m*x^3 ≤ ∑ i ∈ s, p i*a i^3 := by
  have h := mix_support s a p ha hp hn
  rw [he,hx] at h
  linarith only [h]

end Ranked
end Reveal
