import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

structure Law (Ω : Type) [Fintype Ω] where
  prob : Ω → ℝ
  pos : ∀ i, 0 ≤ prob i
  norm : ∑ i, prob i = 1

variable {Ω : Type} [Fintype Ω] (P : Law Ω)

def mean (g : Ω → ℝ) := ∑ i, P.prob i * g i

lemma mean_const (c : ℝ) : mean P (fun _ => c) = c := by
  rw [mean,←sum_mul,P.norm,one_mul]

lemma mean_mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : mean P f ≤ mean P g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.pos i)

lemma mean_add (f g : Ω → ℝ) :
    mean P (fun i => f i + g i) = mean P f + mean P g := by
  simp only [mean,mul_add,sum_add_distrib]

lemma mean_sub (f g : Ω → ℝ) :
    mean P (fun i => f i - g i) = mean P f - mean P g := by
  simp only [mean,mul_sub,sum_sub_distrib]

lemma mean_mul (f : Ω → ℝ) (a : ℝ) :
    mean P (fun i => a * f i) = a * mean P f := by
  unfold mean
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

lemma mean_mul_right (f : Ω → ℝ) (a : ℝ) :
    mean P (fun i => f i * a) = mean P f * a := by
  simp only [mean, sum_mul, mul_assoc]

lemma mean_div (f : Ω → ℝ) (a : ℝ) :
    mean P (fun i => f i / a) = mean P f / a := by
  simp only [div_eq_mul_inv,mean_mul_right]

lemma mean_abs (f : Ω → ℝ) : |mean P f| ≤ mean P (fun i => |f i|) := by
  apply abs_le.mpr
  constructor
  · have h := mean_mono P (f:=fun i => 0) (g:=fun i => |f i| + f i)
      (fun i => by dsimp only; linarith [neg_le_abs (f i)])
    rw [mean_add,mean_const] at h
    linarith
  · exact mean_mono P (fun i => le_abs_self _)

def coin (p success failure : ℝ) := p * success + (1-p) * failure
def factor (a p x : ℝ) := (1 - a*x) / (1 - a*p)

theorem fair {p a : ℝ} (ok : 0 < 1 - a*p) :
    coin p (factor a p 1) (factor a p 0) = 1 := by
  unfold coin factor
  field_simp
  ring

theorem covariance {p a b : ℝ} (ha : 0 < 1-a*p) (hb : 0 < 1-b*p) :
    coin p (factor a p 1 * factor b p 1) (factor a p 0 * factor b p 0) =
      1 + a*b*p*(1-p)/((1-a*p)*(1-b*p)) := by
  unfold coin factor
  field_simp
  ring

theorem short_identity {count load p x : ℝ}
    (room : 0 < 2-count) (safe : 0 < 2-load) (small : p < 2-count) :
    let F := (2-count)/(2-load)
    F * factor (1/(2-count)) p x = (2-(count+x))/(2-(load+p/F)) := by
  dsimp only [factor]
  have ne : 2-count-p ≠ 0 := by linarith
  have h : 2-count ≠ 0 := by linarith
  have h' : 2-load ≠ 0 := by linarith
  rw [show 2-(load+p/((2-count)/(2-load))) = (2-load)*(2-count-p)/(2-count) by
    field_simp; ring]
  rw [show 1-1/(2-count)*p = (2-count-p)/(2-count) by field_simp]
  field_simp
  ring

theorem long_identity {F p : ℝ} (h : 0 < F) (hp : p < 1) :
    1 / (F * factor 1 p 0) = 1/F - p/F := by
  simp only [factor,one_mul,sub_zero]
  have n : 1-p ≠ 0 := by linarith
  field_simp

end
end ArcColour
