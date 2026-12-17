import WinParity

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Arithmetic of a collinear quadruple of scalar displacements.
A lift records an integer together with the nearby integer to its rotation. -/

abbrev Lift := ℤ × ℤ

def cross (u v : Lift) : ℤ := u.1*v.2-u.2*v.1
def mid (a b c d : Lift) : ℤ := a.1*d.2+a.2*d.1-b.1*c.2-b.2*c.1
def endTerm (a b c d : Lift) : ℤ := a.2*d.2-b.2*c.2
def err (t : ℝ) (a : Lift) := (a.1:ℝ)*t - a.2

theorem match_other {a b c d : Lift}
    (hn : a.1 ≠ 0) (he : a.1*d.1 = b.1*c.1) (hm : mid a b c d = 0)
    (hc : cross a b = 0) : cross c d = 0 := by
  unfold cross at *
  unfold mid at hm
  apply (mul_eq_zero.mp (show a.1 * (c.1*d.2 - c.2*d.1) = 0 from ?_)).resolve_left hn
  have h1 : a.1*d.2-b.1*c.2 = 0 := by
    apply (mul_eq_zero.mp (show a.1*(a.1*d.2-b.1*c.2) = 0 from ?_)).resolve_left hn
    linear_combination a.1 * hm + c.1 * hc - a.2 * he
  linear_combination c.1 * h1 - c.2 * he

theorem match_lifts {a b c d : Lift}
    (hn : a.1 ≠ 0) (he : a.1*d.1 = b.1*c.1) (hm : mid a b c d = 0)
    (ht : endTerm a b c d = 0) :
    (cross a b = 0 ∧ cross c d = 0) ∨ (cross a c = 0 ∧ cross b d = 0) := by
  have h : cross a b * cross a c = 0 := by
    unfold cross
    unfold mid at hm
    unfold endTerm at ht
    linear_combination -(a.1^2)*ht + a.1*a.2*hm - a.2^2*he
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl ⟨h,match_other hn he hm h⟩
  · have h1 : mid a c b d = 0 := by unfold mid at *; linear_combination hm
    exact Or.inr ⟨h,match_other hn (he.trans (mul_comm _ _)) h1 h⟩

theorem near_product (t : ℝ) {a b c d : Lift} (he : a.1*d.1 = b.1*c.1) :
    err t a * err t d - err t b * err t c =
      (endTerm a b c d:ℝ) - t * mid a b c d := by
  have h : (a.1:ℝ)*d.1 = (b.1:ℝ)*c.1 := by exact_mod_cast he
  unfold err mid endTerm
  push_cast
  linear_combination t^2*h

theorem near_sum (t : ℝ) {a b c d : Lift} (he : a.1*d.1 = b.1*c.1) :
    (mid a b c d:ℝ) =
      -(a.1:ℝ)*err t d - err t a*d.1 + (b.1:ℝ)*err t c + err t b*c.1 := by
  have h : (a.1:ℝ)*d.1 = (b.1:ℝ)*c.1 := by exact_mod_cast he
  unfold err mid
  push_cast
  linear_combination 2*t*h

end Bundles
end Reveal
