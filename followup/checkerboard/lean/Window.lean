import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform averages on an interval of length one. -/
open MeasureTheory intervalIntegral Set
namespace Board.Grid
noncomputable section

def avg (f : ℝ → ℝ) := ∫ u in (-(1/2):ℝ)..1/2, f u
def smooth (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := avg fun v => f (x+c*v)
def basic : Set ℝ := Ioo (-(1/2)) (1/2)

theorem order : (-(1/2):ℝ) ≤ 1/2 := by norm_num

@[simp] theorem avg_const (a : ℝ) : avg (fun _ => a) = a := by
  unfold avg
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem avg_flip (f : ℝ → ℝ) : avg (fun u => f (-u)) = avg f := by
  unfold avg
  rw [integral_comp_neg]
  simp

theorem avg_bounds {g : ℝ → ℝ} {a : ℝ}
    (hi : IntervalIntegrable g volume (-(1/2)) (1/2)) (h : ∀ x ∈ basic, g x ≤ a) :
    avg g ≤ a := by
  conv_rhs => rw [← avg_const a]
  exact integral_mono_on_of_le_Ioo order hi (continuous_const.intervalIntegrable _ _) h

theorem avg_lower {g : ℝ → ℝ} {a : ℝ}
    (hi : IntervalIntegrable g volume (-(1/2)) (1/2)) (h : ∀ x ∈ basic, a ≤ g x) :
    a ≤ avg g := by
  conv_lhs => rw [← avg_const a]
  exact integral_mono_on_of_le_Ioo order (continuous_const.intervalIntegrable _ _) hi h

theorem avg_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-(1/2)) (1/2))
    (hg : IntervalIntegrable g volume (-(1/2)) (1/2)) :
    avg (fun x => f x + g x) = avg f + avg g :=
  intervalIntegral.integral_add hf hg

theorem smooth_eq (c : ℝ) (f : ℝ → ℝ) (x : ℝ) (hc : c ≠ 0) :
    smooth c f x = c⁻¹ * ∫ t in (x-c/2)..(x+c/2), f t := by
  unfold smooth avg
  rw [integral_comp_add_mul f hc,smul_eq_mul,show x+c* -(1/2)=x-c/2 by ring,
    show x+c*(1/2)=x+c/2 by ring]

theorem smooth_cont {c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (hc : c ≠ 0) :
    Continuous (smooth c f) := by
  have p := intervalIntegral.continuous_primitive hf 0
  have eq : smooth c f = fun x => c⁻¹ * ((∫ t in (0:ℝ)..x+c/2, f t) -
      (∫ t in (0:ℝ)..x-c/2, f t)) := by
    ext x
    rw [smooth_eq _ _ _ hc]
    congr 1
    have z := integral_add_adjacent_intervals (hf 0 (x-c/2)) (hf (x-c/2) (x+c/2))
    linarith
  rw [eq]
  exact continuous_const.mul ((p.comp (continuous_id.add continuous_const)).sub
    (p.comp (continuous_id.sub continuous_const)))

structure Band (f : ℝ → ℝ) (M : ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  bd : ∀ x, f x ≤ M
  cost : ∀ a b : ℝ, a ≤ b → (∫ x in a..b, f x) ≤ M

namespace Band

variable {f : ℝ → ℝ} {M : ℝ} (h : Band f M)
include h

theorem comp_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Measurable g) : Integrable (fun x => f (g x)) μ := by
  apply (integrable_const M).mono' (h.meas.comp hg).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (h.nn _)]
    exact h.bd _

theorem comp_interval {g : ℝ → ℝ} (hg : Measurable g) (a b : ℝ) :
    IntervalIntegrable (fun x => f (g x)) volume a b :=
  ⟨h.comp_int hg,h.comp_int hg⟩

theorem local_int (a b : ℝ) : IntervalIntegrable f volume a b :=
  h.comp_interval measurable_id a b

theorem blur {c : ℝ} (hc : c ≠ 0) : Band (smooth c f) M where
  meas := (smooth_cont h.local_int hc).measurable
  nn x := avg_lower (h.comp_interval (by fun_prop) _ _) fun _ _ => h.nn _
  bd x := avg_bounds (h.comp_interval (by fun_prop) _ _) fun _ _ => h.bd _
  cost a b hab := by
    have swap : (∫ x in a..b, smooth c f x) =
        avg (fun v => ∫ x in a..b, f (x+c*v)) := by
      unfold smooth avg
      simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le order]
      apply MeasureTheory.integral_integral_swap
      exact h.comp_int (g:=fun p : ℝ × ℝ => p.1+c*p.2) (by fun_prop)
    rw [swap]
    have hh : IntervalIntegrable (fun v => ∫ x in a..b, f (x+c*v)) volume (-(1/2)) (1/2) := by
      simp_rw [integral_comp_add_right]
      have p := intervalIntegral.continuous_primitive h.local_int 0
      have eq (v : ℝ) : (∫ x in a+c*v..b+c*v, f x) =
          (∫ x in (0:ℝ)..b+c*v, f x) - (∫ x in (0:ℝ)..a+c*v, f x) := by
        linarith [integral_add_adjacent_intervals (h.local_int 0 (a+c*v))
          (h.local_int (a+c*v) (b+c*v))]
      simp_rw [eq]
      exact ((p.comp (show Continuous (fun v : ℝ => b+c*v) by fun_prop)).sub
        (p.comp (show Continuous (fun v : ℝ => a+c*v) by fun_prop))).intervalIntegrable _ _
    apply avg_bounds hh
    intro v _
    rw [integral_comp_add_right]
    exact h.cost _ _ (by linarith)

end Band
end
end Board.Grid
