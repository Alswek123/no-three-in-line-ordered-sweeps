import SweepHinge
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open Finset
open scoped Classical Real
namespace MonoSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

open MeasureTheory Set

def turn (t : ℝ) := (1-t)/(1+t)

theorem turn_in {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : turn t ∈ Icc (0:ℝ) 1 := by
  have h := ht.1
  unfold turn
  exact ⟨div_nonneg (sub_nonneg.mpr ht.2) (by positivity),
    (div_le_one (by positivity : 0 < 1+t)).mpr (by linarith)⟩

theorem twice {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : turn (turn t) = t := by
  have h := ht.1
  have H := (turn_in ht).1
  have z : 1 + turn t ≠ 0 := by positivity
  rw [turn,div_eq_iff z]
  unfold turn
  field_simp
  ring

theorem turn_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt turn (-2/(1+t)^2) t := by
  have h := ht.1
  have d : HasDerivAt (fun t : ℝ => 1-t) (-1) t := by
    simpa using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)
  have e : HasDerivAt (fun t : ℝ => 1+t) 1 t := by
    simpa using (hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id' t)
  convert d.div e (by dsimp;positivity) using 1
  ring

theorem angle (g : ℝ → ℝ) :
    (∫ t in Icc (0:ℝ) 1, g (turn t)/(1+t)^2) =
      (1/2) * ∫ t in Icc (0:ℝ) 1, g t := by
  let I := Icc (0:ℝ) 1
  have hi : InjOn turn I := by
    intro x hx y hy e
    exact (twice hx).symm.trans ((congrArg turn e).trans (twice hy))
  have he : turn '' I = I := by
    ext t
    exact ⟨fun ⟨u,hu,e⟩ => e ▸ turn_in hu, fun ht => ⟨turn t,turn_in ht,twice ht⟩⟩
  have dv (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt turn (-2/(1+x)^2) I x := (turn_deriv hx).hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc dv hi g
  rw [he] at h
  change _ = (1/2) * ∫ t in I, g t
  rw [h,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  simp only [smul_eq_mul,abs_div,abs_pow,abs_neg,abs_of_pos (by norm_num : 0 < (2:ℝ)),sq_abs]
  ring

theorem turn_height {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    (g (turn (a/b))/(1+a/b)^2) / b^2 = g ((b-a)/(b+a))/(b+a)^2 := by
  have e : turn (a/b) = (b-a)/(b+a) := by
    unfold turn
    field_simp
  rw [e]
  field_simp
  ring

end MonoSweep
