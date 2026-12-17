import RankCubes

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! Verification on whole cells, not just the grid of ranks. -/

variable {x u v s t a b d : ℝ}

theorem bernstein (hx : 0 ≤ x) (hy : x ≤ 1)
    (h0 : a ≤ t*u^3) (h1 : 2*a+b ≤ 3*t*u^2*v)
    (h2 : a+2*b ≤ 3*t*u*v^2) (h3 : b ≤ t*v^3) :
    (1-x)*a + x*b ≤ t*((1-x)*u+x*v)^3 := by
  have h : 0 ≤ 1-x := by linarith
  linarith only [
    mul_le_mul_of_nonneg_left h0 (show 0 ≤ (1-x)^3 by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1-x)^2*x by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1-x)*x^2 by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ x^3 by positivity)]

theorem whole_cell {A : ℝ}
    (hx : 0 ≤ x) (hy : x ≤ 1) (ht : 0 ≤ t) (hts : t ≤ s)
    (hu : 0 ≤ u) (hv : u ≤ v) (hA : u+x*(v-u) ≤ A)
    (h0 : a ≤ t*u^3) (h1 : 3*a+d ≤ 3*t*u^2*v)
    (h2 : 3*a+2*d ≤ 3*t*u*v^2) (h3 : a+d ≤ t*v^3) :
    a+x*d ≤ s*A^3 := by
  have e := bernstein (a:=a) (b:=a+d) hx hy h0 (by linarith only [h1])
    (by linarith only [h2]) h3
  rw [show (1-x)*a+x*(a+d)=a+x*d by ring,
    show (1-x)*u+x*v=u+x*(v-u) by ring] at e
  have f := add_nonneg hu (mul_nonneg hx (sub_nonneg.mpr hv))
  exact e.trans (mul_le_mul hts (pow_le_pow_left₀ f hA 3)
    (pow_nonneg f _) (ht.trans hts))

theorem cubic_minor {y : ℝ}
    (h0 : d^3 ≤ a) (h1 : d^3 ≤ b) (hx : 0 ≤ x) (hy : x ≤ 1)
    (he : y^3=(1-x)*a+x*b) :
    d ≤ y := by
  have h : d^3 ≤ y^3 := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h1 hx]
  by_contra! hh
  have p : 0 < (d-y)^2 + 3*(d+y)^2 := by
    have z : 0 < d-y := sub_pos.mpr hh
    positivity
  linarith only [h,mul_pos (sub_pos.mpr hh) p]

end Ranked
end Reveal
