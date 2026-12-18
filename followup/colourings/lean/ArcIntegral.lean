import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import ArcBernstein

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section
open MeasureTheory

def prim7 (a b c d e g h y : ℝ) :=
  a*y + b*y^2/2 + c*y^3/3 + d*y^4/4 + e*y^5/5 + g*y^6/6 + h*y^7/7

lemma diff7 (a b c d e g h y : ℝ) :
    HasDerivAt (prim7 a b c d e g h)
      (a + b*y + c*y^2 + d*y^3 + e*y^4 + g*y^5 + h*y^6) y := by
  have u : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id' _
  have ha := u.const_mul a
  have hb := ha.add (((u.pow 2).const_mul b).div_const 2)
  have hc := hb.add (((u.pow 3).const_mul c).div_const 3)
  have hd := hc.add (((u.pow 4).const_mul d).div_const 4)
  have he := hd.add (((u.pow 5).const_mul e).div_const 5)
  have hg := he.add (((u.pow 6).const_mul g).div_const 6)
  have hh := hg.add (((u.pow 7).const_mul h).div_const 7)
  convert hh using 1
  norm_num
  ring

lemma int7 (a b c d e g h x : ℝ) :
    (∫ y in (0:ℝ)..x, a + b*y + c*y^2 + d*y^3 + e*y^4 + g*y^5 + h*y^6) =
      prim7 a b c d e g h x := by
  have t : Continuous (fun y : ℝ => a + b*y + c*y^2 + d*y^3 + e*y^4 + g*y^5 + h*y^6) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => diff7 a b c d e g h y) (t.intervalIntegrable _ _)]
  simp [prim7]

theorem inner (x t : ℝ) :
    (∫ r in (0:ℝ)..1, f (x-r*t)) = G x t := by
  have h := int7 (f x) (2*B x*t) (3*Cc x*t^2) (-4*t^3) 0 0 0 1
  simp only [zero_mul,add_zero,neg_mul,←sub_eq_add_neg,←translate] at h
  rw [h]
  unfold prim7 G
  ring

theorem outer (x : ℝ) :
    (∫ t in (0:ℝ)..x, f (x-t)*G x t) = J x/2 := by
  have h := int7 ((f x)^2) (3*f x*B x) (4*f x*Cc x+2*(B x)^2)
    (5*(-f x+B x*Cc x)) (-6*B x+3*(Cc x)^2) (-7*Cc x) 4 x
  have q : ∀ t : ℝ, f (x-t)*G x t =
      (f x)^2 + 3*f x*B x*t + (4*f x*Cc x+2*(B x)^2)*t^2 +
      5*(-f x+B x*Cc x)*t^3 + (-6*B x+3*(Cc x)^2)*t^4 +
      (-7*Cc x)*t^5 + 4*t^6 := by
    intro t; rw [product]; ring
  simp_rw [q]
  rw [h]
  unfold prim7 J f B Cc
  ring

theorem integral_margin {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    (2001/2000:ℝ)^2 * (∫ t in (0:ℝ)..x, f (x-t)*(∫ r in (0:ℝ)..1, f (x-r*t))) *
      (61/100) < 999/1000 := by
  simp_rw [inner]
  rw [outer]
  exact risk_margin lo hi

end
end ArcColour
