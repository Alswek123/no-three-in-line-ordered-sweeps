import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Coordinate and Taylor identities in the envelope calculation. Variables standing
for derivatives are scalars. The geometric construction is in the paper.
-/
namespace PrimeArc
section Polynomial
variable {K : Type*} [CommRing K]

def det3 (a b c d e f g h i : K) : K :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def polar (x y u v w : K) : K :=
  x^2*w-2*x*y*v+y^2*u

theorem hessian_chart (d g x y u v w : K) :
    det3 u v ((d-1)*x) v w ((d-1)*y) ((d-1)*x) ((d-1)*y) (d*(d-1)*g) =
      d*(d-1)*g*(u*w-v^2) - (d-1)^2*polar x y u v w := by
  unfold det3 polar
  ring

theorem polar_derivative (a v w r : K) :
    2*a*v*w+a^2*r-2*a*w*v = a^2*r := by ring

/-- Differentiating the restricted equation twice and three times in y. -/
theorem restriction_jet (h j v w : K)
    (hv : h^2*v = 2) (hw : h^2*w+6*h*j*v = 0) :
    h^3*w = -12*j := by
  linear_combination h*hw - 6*j*hv

/-- The differentiated quotient equation in the normal direction. -/
theorem quotient_jet (d N h j a v b c : K)
    (e : d+2*N = 4)
    (h0 : h*b = (d-1+2*(N-1))*a)
    (h1 : h*(h*c+j*b) = h*(d-2+2*(N-1))*v-2*j*a) :
    h*b = a ∧ h*(h*c+3*j*b) = 0 := by
  have k : h*b = a := by linear_combination h0 + a*e
  refine ⟨k,?_⟩
  linear_combination h1 + 2*j*k + h*v*e

/-- The second derivative of the implicit equation gives the polar on the branch. -/
theorem polar_along (h x y X Y u v w : K)
    (diff : u*x^2+2*v*x*y+w*y^2+h*(x*Y-y*X) = 0) :
    polar (-h*y) (h*x) u v w = -h^3*(x*Y-y*X) := by
  unfold polar
  linear_combination h^2*diff

end Polynomial

section Branch
variable {K : Type*} [Field K]

theorem double_contact (h j a b c v w : K)
    (hn : h ≠ 0)
    (h0 : h*b = a) (h1 : h*(h*c+3*j*b) = 0)
    (hv : h^2*v = 2) (hw : h^3*w = -12*j) :
    a^2*v = 2*b^2 ∧ a^2*w = 4*b*c := by
  have hc := (mul_eq_zero.mp h1).resolve_left hn
  subst a
  constructor
  · linear_combination b^2*hv
  · apply mul_left_cancel₀ hn
    linear_combination b^2*hw - 4*b*hc

theorem branch_relation (h V w F B : K)
    (hn : h ≠ 0) (hd : h*V = F*B) (eq : -h^3*w = 2*B^2) :
    2*V^2 = -h*F^2*w := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination 2*(h*V+F*B)*hd - F^2*eq

/-- The orders (2,3) on a contact would force these incompatible leading terms. -/
theorem cusp (u h l : K) (hl : l ≠ 0) (h2 : (2:K) ≠ 0)
    (mult : h*u^2 = l) (lead : 2*l^2 = -h*u^2*(6*l)) : False := by
  have f : ((2:K)^3)*l^2 = 0 := by
    linear_combination lead - 6*l*mult
  exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 hl) f

end Branch
end PrimeArc
