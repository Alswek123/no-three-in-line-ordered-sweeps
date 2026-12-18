import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ArcColour
open Finset
set_option maxHeartbeats 4300000
set_option maxRecDepth 6000

noncomputable section

def f (x : ℝ) := 10/7 - (2*x-1) + (2*x-1)^3 / 2
def hand (x : ℝ) := 2001/2000 * f x
def B (x : ℝ) := -6*x^2 + 6*x - 1/2
def Cc (x : ℝ) := 4*x-2
def G (x t : ℝ) := f x + B x*t + Cc x*t^2 - t^3
def J (x : ℝ) :=
  638*x^7/105 - 319*x^6/15 + 139*x^5/6 + 341*x^4/84 -
  883*x^3/42 + 135*x^2/28 + 729*x/98

theorem reflect (x : ℝ) : (hand x + hand (1 - x))/2 = 2001/1400 := by
  unfold hand f
  ring

theorem envelope (z : ℝ) (lo : -1 ≤ z) (hi : z ≤ 1) :
    (z - z^3/2)^2 ≤ 8/27 := by
  have h : 0 ≤ 8/3-z^2 := by nlinarith
  have le := mul_nonneg (sq_nonneg (2/3-z^2)) h
  linarith only [show 8/27 - (z - z^3/2)^2 = (2/3-z^2)^2*(8/3-z^2)/4 by ring,le]

theorem f_range {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    4/5 ≤ f x ∧ f x ≤ 99/50 := by
  have le := envelope (2*x-1) (by linarith) (by linarith)
  set z := 2*x-1
  set y := z-z^3/2
  rw [show f x = 10/7-y by unfold y z f; ring]
  constructor
  · nlinarith [sq_nonneg (y-11/20)]
  · nlinarith [sq_nonneg (y+11/20)]

theorem hand_range {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 < hand x ∧ hand x ≤ 199/100 := by
  unfold hand
  obtain ⟨a,b⟩ := f_range lo hi
  constructor <;> linarith

theorem translate (x t r : ℝ) :
    f (x-r*t) = f x + 2*B x*t*r + 3*Cc x*t^2*r^2 - 4*t^3*r^3 := by
  unfold B Cc f
  ring

theorem product (x t : ℝ) :
    f (x-t)*G x t =
      (f x)^2 + 3*f x*B x*t + (4*f x*Cc x+2*(B x)^2)*t^2 +
      5*(-f x+B x*Cc x)*t^3 + (-6*B x+3*(Cc x)^2)*t^4 -
      7*Cc x*t^5 + 4*t^6 := by
  rw [show f (x-t) = f x + 2*B x*t + 3*Cc x*t^2 - 4*t^3 by
    simpa using translate x t 1]
  unfold G
  ring

end
end ArcColour
