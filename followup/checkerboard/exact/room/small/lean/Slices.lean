import Moments
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory intervalIntegral
namespace Board
noncomputable section

def line (a b c s x : ℝ) := x*a+(s-x)*b+(1-s)*c

def slice (n : ℕ) (a b c s : ℝ) := ∫ x in (0:ℝ)..s, (line a b c s x)^n
def area (n : ℕ) (a b c : ℝ) := ∫ s in (0:ℝ)..1, slice n a b c s

theorem slice_cont {X : Type} [TopologicalSpace X] (n : ℕ)
    {a b c s : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hs : Continuous s) :
    Continuous (fun x => slice n (a x) (b x) (c x) (s x)) := by
  unfold slice
  apply continuous_parametric_intervalIntegral_of_continuous _ hs
  unfold Function.uncurry line
  fun_prop

theorem h2cont (n : ℕ) (b : ℝ) : Continuous (fun a => H₂ a b n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => simp only [H₂]; fun_prop

theorem h3cont (n : ℕ) (a c : ℝ) : Continuous (fun b => H₃ a b c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => simp only [H₃]; exact (continuous_const.mul ih).add (h2cont _ _)

variable (n : ℕ) (a b c s : ℝ)

theorem line_deriv (x : ℝ) : HasDerivAt (fun z => line a b c s z ^ (n+1))
    (((n:ℝ)+1)*(a-b)*line a b c s x ^ n) x := by
  have h : HasDerivAt (line a b c s) (a-b) x := by
    change HasDerivAt (fun z => line a b c s z) (a-b) x
    simpa [line,sub_eq_add_neg] using ((((hasDerivAt_id' x).mul_const a).add
      (((hasDerivAt_id' x).const_sub s).mul_const b)).add_const ((1-s)*c))
  convert h.pow (n+1) using 1
  simp
  ring

theorem slice_eq :
    ((n:ℝ)+1)*(a-b) * slice n a b c s =
      (s*a+(1-s)*c)^(n+1) - (s*b+(1-s)*c)^(n+1) := by
  unfold slice
  rw [← intervalIntegral.integral_const_mul]
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=s)
    (fun x _ => line_deriv n a b c s x)
    (by apply Continuous.intervalIntegrable; unfold line; fun_prop)
  simpa [line] using eq

end
end Board
