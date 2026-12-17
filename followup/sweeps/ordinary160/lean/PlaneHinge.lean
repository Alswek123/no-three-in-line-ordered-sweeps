import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Finset
open scoped Classical Real
namespace PlaneSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

def part (x : ℝ) := max 0 x
def lerp (t a b : ℝ) := (1-t)*a+t*b

lemma lerp_mono {t a b c d : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (ac : a ≤ c) (bd : b ≤ d) : lerp t a b ≤ lerp t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr h1)) (mul_le_mul_of_nonneg_left bd h0)

lemma part_lerp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (a b : ℝ) :
    part (lerp t a b) ≤ lerp t (part a) (part b) := by
  apply max_le
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (le_max_left _ _))
      (mul_nonneg h0 (le_max_left _ _))
  exact lerp_mono h0 h1 (le_max_right _ _) (le_max_right _ _)

lemma square_lerp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (a b : ℝ) :
    lerp t a b ^ 2 ≤ lerp t (a^2) (b^2) := by
  unfold lerp
  linarith [show 0 ≤ t*(1-t)*(a-b)^2 from
    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)]

lemma negative_corner {c : ℝ} (h : c ≤ 0) (u : ℝ) :
    c * part u ≤ min 0 (c*u) :=
  le_min (mul_nonpos_of_nonpos_of_nonneg h (le_max_left _ _))
    (mul_le_mul_of_nonpos_left (le_max_right _ _) h)

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

lemma part_sum (h : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    part (∑ i, w i * x i) ≤ ∑ i, w i * part (x i) := by
  apply max_le
  · exact sum_nonneg fun i _ => mul_nonneg (h i) (le_max_left _ _)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (h i)

lemma square_sum (h : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (x : ι → ℝ) :
    (∑ i, w i * x i)^2 ≤ ∑ i, w i * (x i)^2 := by
  let a := ∑ i, w i*x i
  have c : ∀ i, w i*x i*(2*a)-w i*a^2 ≤ w i*x i^2 := fun i => by
    linarith [show 0 ≤ w i*(a-x i)^2 from mul_nonneg (h i) (sq_nonneg _)]
  have z := sum_le_sum (s:=univ) fun i _ => c i
  rw [sum_sub_distrib,← sum_mul,← sum_mul,hw] at z
  change a^2 ≤ _
  change a*(2*a)-1*a^2 ≤ _ at z
  linarith

theorem mass_bound (h : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (x : ι → ℝ) (M : ℝ)
    (hm : ∀ i, x i ≤ M) : (∑ i, w i*x i) ≤ M := by
  calc
    _ ≤ ∑ i, w i*M := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (h i)
    _ = M := by rw [← sum_mul,hw,one_mul]

end PlaneSweep
