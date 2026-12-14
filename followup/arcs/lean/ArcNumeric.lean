import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
open Finset
noncomputable section
namespace ArcLift

/-! The real inequalities used for long windows. -/

def scale (Q : ℝ) : ℝ := 16*Q/5 + 1/2
def pay (a x : ℝ) : ℝ := 3*a^2*x - x^3
def fee (a q : ℝ) : ℝ := pay a (2*q+2) - pay a (2*q)
def width (a q : ℝ) := 6*a^3-4*pay a (2*q)+32*(q^3-q)
def gap (a Q : ℝ) := (6*a^2-8)*(8/5)*Q-2*a^3-32*Q^3

lemma cube_tangent (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    3*a^2*x-2*a^3 ≤ x^3 := by
  have h : 0 ≤ (x-a)^2*(x+2*a) := by positivity
  linarith only [h]

lemma pay_mono {x y a : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (ha : y ≤ a) :
    pay a x ≤ pay a y := by
  have hy := hx.trans h
  have hp := hy.trans ha
  have xa := h.trans ha
  have t1 : x^2 ≤ a^2 := by gcongr
  have t2 : x*y ≤ a*a := by gcongr
  have t3 : y^2 ≤ a^2 := by gcongr
  have b : 0 ≤ (y-x)*(3*a^2-(x^2+x*y+y^2)) :=
    mul_nonneg (sub_nonneg.mpr h) (by linarith)
  unfold pay
  linarith only [b]

lemma price_signs {q r : ℝ} (hq : 6 ≤ q) (hr : 0 ≤ r) (hu : r ≤ 1) :
    let a := scale (q+r)
    2*q+2 ≤ a ∧ 6*a^2-8 > 0 ∧ 0 ≤ fee a q ∧ a^3 ≤ pay a (2*q) := by
  dsimp only [scale]
  set a : ℝ := 16 * (q+r)/5+1/2
  have h₁ : 2*q+2 ≤ a := by unfold a; linarith
  have h₂ : a ≤ 4*q := by unfold a; linarith
  clear_value a
  refine ⟨h₁,?_,sub_nonneg.mpr (pay_mono (by linarith) (by linarith) h₁),?_⟩
  · nlinarith [sq_nonneg (a-3)]
  · have hh : 2*q ≤ a := by linarith
    have he := pay_mono (a:=a) (x:=a/2) (by linarith) (show a/2 ≤ 2*q by linarith) hh
    have hn : 0 ≤ a := by linarith
    unfold pay at *
    linarith only [he,show 0 ≤ a^3 by positivity]

lemma heavy {q r L : ℝ} (hq : 6 ≤ q) (hr : 0 ≤ r) (hu : r ≤ 1)
    (lo : 2*q ≤ L) (hi : L ≤ 2*q+2) :
    let a := scale (q+r)
    3*a^2*L - pay a (2*q) ≤ 2*L^3-4*L := by
  dsimp only
  let a := scale (q+r)
  have h₀ : 0 ≤ q := by linarith
  have le : a ≤ 23*q/6 := by unfold a scale; linarith
  have large : 3*q ≤ a := by unfold a scale; linarith
  have ha : 0 ≤ a := by linarith
  have up : a^2 ≤ (23*q/6)^2 := by gcongr
  have dn : (3*q)^2 ≤ a^2 := by gcongr
  have sn : 6*(2*q)^2-4-3*a^2 ≤ 0 := by linarith [sq_nonneg q]
  have aux := mul_le_mul_of_nonpos_left (show L-2*q ≤ 2 by linarith) sn
  have iso : 0 < 8*q^3-241/6*q^2-8*q-8 := by
    have h : 0 ≤ q-6 := by linarith
    linarith only [h,pow_nonneg h 2,pow_nonneg h 3]
  change 3*a^2*L-pay a (2*q) ≤ _
  unfold pay
  linarith only [cube_tangent L (2*q) (by linarith) (by positivity),aux,up,iso]

set_option maxHeartbeats 1000000 in
lemma endpoints {q r : ℝ} (hq : 6 ≤ q) (hr : 0 ≤ r) :
    let a := scale (q+r)
    0 < width a q ∧ 0 < gap a (q+r) ∧ 0 < gap a (q+r)+(width a q/4-fee a q)*r := by
  dsimp only
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 ≤ u ∧ q = 6+u := ⟨q-6, by linarith, by ring⟩
  subst q
  let a := scale (6+u+r)
  have first : 1000*width a (6+u) =
      196608*r^3 + 344064*r^2*u + 2156544*r^2 + 98304*r*u^2 +
      1287168*r*u + 4198464*r + 14848*u^3 + 282624*u^2 + 1764304*u +
      3619278 := by unfold width a scale pay; ring
  have second : 1000*gap a (6+u+r) =
      768*r^3 + 2304*r^2*u + 13824*r^2 + 2304*r*u^2 + 27648*r*u +
      67744*r + 768*u^3 + 13824*u^2 + 67744*u + 74438 := by unfold gap a scale; ring
  have p3 : 0 ≤ (r-1/4)^2*(r+1/2) := by positivity
  have quad : 0 < 306960*r^2-500529/2*r+59486 := by
    linarith only [sq_nonneg (1227840*r-500529)]
  have rest : 0 < 49152*r^4 + 478464*r^3 + 306960*r^2 - 679953/2*r + 74438 := by
    linarith only [p3,quad,pow_nonneg hr 4]
  have third : 1000*(gap a (6+u+r)+(width a (6+u)/4-fee a (6+u))*r) =
      86016*r^3*u+24576*r^2*u^2+201216*r^2*u+3712*r*u^3+35520*r*u^2+
      24244*r*u+768*u^3+13824*u^2+67744*u+
      (49152*r^4 + 478464*r^3 + 306960*r^2 - 679953/2*r + 74438) := by
    unfold gap width fee pay a scale
    ring
  refine ⟨?_,?_,?_⟩
  · apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 1000 by norm_num)
    rw [first]
    positivity
  · apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 1000 by norm_num)
    rw [second]
    positivity
  · apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 1000 by norm_num)
    rw [third]
    exact add_pos_of_nonneg_of_pos (by positivity) rest

theorem long_finish {p q r d T E m W : ℝ} (hp : 0 < p)
    (hq : 6 ≤ q) (hr : 0 ≤ r) (hu : r ≤ 1) (te : E ≤ T) (ne : 0 ≤ E)
    (cap : T ≤ 4*d) (rare : E ≤ p*r)
    (upper : W ≤ 32*p*(q+r)^3-32*d*(q^3-q)+8*m)
    (lower : let a := scale (q+r)
             6*a^2*m-2*a^3*(p-d)-(pay a (2*q)-a^3)*T-fee a q*E ≤ W) :
    m < 8/5*(q+r)*p := by
  let a := scale (q+r)
  obtain ⟨_,coef,cpos,inc⟩ := price_signs hq hr hu
  obtain ⟨wj,gh,last⟩ := endpoints hq hr
  change 0 < width a q at wj
  change 0 < gap a (q+r) at gh
  change 0 < gap a (q+r)+(width a q/4-fee a q)*r at last
  have margins : 0 < p * gap a (q+r) + width a q*d - fee a q*E := by
    have l := mul_le_mul_of_nonneg_left (show E/4 ≤ d by linarith) wj.le
    by_cases b : 0 ≤ width a q/4-fee a q
    · linarith only [l,mul_pos hp gh,mul_nonneg b ne]
    · have g := mul_le_mul_of_nonpos_left rare (le_of_not_ge b)
      linarith only [g,l,mul_pos hp last]
  change 0 < 6*a^2-8 at coef
  apply lt_of_mul_lt_mul_left _ coef.le
  have cc := mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr inc)
  change (pay a (2*q)-a^3)*T ≤ (pay a (2*q)-a^3)*(4*d) at cc
  change 6*a^2*m-2*a^3*(p-d)-(pay a (2*q)-a^3)*T-fee a q*E ≤ W at lower
  unfold gap width at margins
  linarith only [margins,cc,lower,upper]

end ArcLift
