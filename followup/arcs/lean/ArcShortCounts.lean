import ArcDoubles

noncomputable section
open Finset
namespace ArcLift.Repeated

variable {p r N M : ℕ} {A B : Board}

private lemma linearize {r x y : ℝ} (hr : 1 ≤ r)
    (h : r^2*x ≤ r^2*y) : x ≤ y :=
  le_of_mul_le_mul_left h (by
      have : 0 < r := by linarith
      positivity)

lemma DoubleSquare.basic_linear (g : DoubleSquare r A B) :
    15*(A.card+B.card) ≤ 28*r+8 := by
  rcases r.eq_zero_or_pos with rfl|hr
  · have ha := g.smallA
    have hb := g.smallB
    omega
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have e := cube_tangent (A.card : ℝ) r (by positivity) (by positivity)
  have f := cube_tangent (B.card : ℝ) r (by positivity) (by positivity)
  have k : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  have bound : 15*((A.card:ℝ)+B.card) ≤ 28*(r:ℝ)+8 := by
    apply linearize h
    linarith only [g.basic,k,e,f]
  exact_mod_cast bound

lemma DoubleSquare.extra_linear (g : DoubleSquare r A B) (inj : Set.InjOn (form (-1)) B) :
    60*A.card+54*B.card ≤ 99*r+32 := by
  rcases r.eq_zero_or_pos with rfl|hr
  · have ha := g.smallA
    have hb := g.smallB
    omega
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have e := cube_tangent (A.card : ℝ) r (by positivity) (by positivity)
  have f := cube_tangent (B.card : ℝ) (3*r/4) (by positivity) (by positivity)
  have k : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  have bound : 60*(A.card:ℝ)+54*B.card ≤ 99*(r:ℝ)+32 := by
    apply linearize h
    linarith only [g.extra inj,k,e,f]
  exact_mod_cast bound

/-- The small remainder, assuming the singleton consequences on double blocks.
The second projection may be injective or may have its own singleton bound. -/
theorem small_one (g : DoubleSquare r A B) (hr : 2*r ≤ p)
    (h : M = N+A.card+B.card) (cap : A.card+B.card ≤ N)
    (tb : B.card+2*N ≤ 2*(p+2))
    (ta : A.card+2*N ≤ 2*(p+2) ∨ Set.InjOn (form (-1)) B) :
    8*M ≤ 9*(p+r)+24 := by
  rcases ta with ta|inj
  · have h' := g.basic_linear
    omega
  · have h' := g.extra_linear inj
    have ha := g.smallA
    omega

/-- The large remainder, assuming the two bounds on partners of double blocks. -/
theorem large_one {a b : ℕ}
    (h : M = N+a+b) (hp : N ≤ p+2) (ha : a ≤ r)
    (t1 : b+2*N+p ≤ 2*(p+2)+2*r) (t2 : b+N+a+b ≤ 2*(p+2)) :
    8*M ≤ 9*(p+r)+22 := by omega

end ArcLift.Repeated
