import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.LinearCombination

/-! Uniform marginals and the pooled projection law, via continuous tests.
All random variables use the same probability space. -/
open MeasureTheory
namespace Paired
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {a b c d : ℝ}

structure Uniform (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  range : ∀ᵐ z ∂μ, X z ∈ Set.Icc (0:ℝ) 1
  test : ∀ f : ℝ → ℝ, Continuous f →
    Integrable (fun z => f (X z)) μ ∧ (∫ z, f (X z) ∂μ) = ∫ x in (0:ℝ)..1, f x

structure Law (μ : Measure Ω) (X Y : Ω → ℝ) (a b c d : ℝ) : Prop where
  left : a < b
  gap : b < c
  right : c < d
  x : Uniform μ X
  y : Uniform μ Y
  both : ∀ f : ℝ → ℝ, Continuous f →
    Integrable (fun z => f (X z + Y z) + f (X z - Y z)) μ ∧
    (∫ z, f (X z + Y z) + f (X z - Y z) ∂μ) =
      (∫ x in a..b, f x) + (∫ x in c..d, f x)

omit [IsProbabilityMeasure μ] in
theorem Uniform.reflect (h : Uniform μ X) : Uniform μ (fun z => 1-X z) := by
  constructor
  · filter_upwards [h.range] with z hz
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  intro f hf
  obtain ⟨i,r⟩ := h.test (fun x => f (1-x)) (by fun_prop)
  rw [intervalIntegral.integral_comp_sub_left f, sub_self, sub_zero] at r
  exact ⟨i,r⟩

omit [IsProbabilityMeasure μ] in
theorem Law.reflect (h : Law μ X Y a b c d) :
    Law μ (fun z => 1-X z) Y (1-d) (1-c) (1-b) (1-a) := by
  refine ⟨sub_lt_sub_left h.right _,sub_lt_sub_left h.gap _,sub_lt_sub_left h.left _,
    h.x.reflect,h.y,?_⟩
  intro f hf
  obtain ⟨i,r⟩ := h.both (fun x => f (1-x)) (by fun_prop)
  have he : (fun z => f (1-X z + Y z) + f (1-X z - Y z)) =
      (fun z => f (1-(X z + Y z)) + f (1-(X z - Y z))) := by
    funext z
    rw [add_comm,show 1-X z-Y z = 1-(X z+Y z) by ring,
      show 1-X z+Y z = 1-(X z-Y z) by ring]
  rw [intervalIntegral.integral_comp_sub_left f,intervalIntegral.integral_comp_sub_left f] at r
  refine ⟨he.symm ▸ i,?_⟩
  rw [he,r,add_comm]

theorem moments (h : Law μ X Y a b c d) :
    (b-a)+(d-c) = 2 ∧ (b^2-a^2)+(d^2-c^2) = 2 ∧
    (b^3-a^3)+(d^3-c^3) = 4 := by
  refine ⟨?_,?_,?_⟩
  · have z := (h.both (fun _ => 1) continuous_const).2
    norm_num [intervalIntegral.integral_const] at z
    linarith
  · have z := (h.both (fun x => x) continuous_id).2
    have k := (h.x.test (fun x => x) continuous_id).2
    have u (x y : ℝ) : (x+y)+(x-y) = 2*x := by ring
    simp only [u,integral_const_mul,k,integral_id] at z
    norm_num at z
    linarith
  · have z := (h.both (fun x => x^2) (by fun_prop)).2
    obtain ⟨ix,hx⟩ := h.x.test (fun x => x^2) (by fun_prop)
    obtain ⟨iy,hy⟩ := h.y.test (fun x => x^2) (by fun_prop)
    have u (x y : ℝ) : (x+y)^2+(x-y)^2 = 2*(x^2+y^2) := by ring
    simp only [u,integral_const_mul,integral_add ix iy,hx,hy,integral_pow] at z
    norm_num at z
    linarith

end
end Paired
