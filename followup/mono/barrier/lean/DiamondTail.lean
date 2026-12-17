import DiamondRemove

open Finset
noncomputable section
namespace Reveal
namespace Diamond

namespace Depend.Model
variable {E Ω : Type} [DecidableEq E] [Fintype Ω]
variable (D : Model E Ω)

open Real

def loss (A : Finset E) : ℝ := ∑ i ∈ A, D.costs i

def probBelow (A : Finset E) (r : ℝ) :=
  D.expct (fun w => if (∑ i ∈ A, D.x i w) ≤ r then 1 else 0)

theorem upper (hg : D.Good) (A : Finset E) :
    D.Z A ≤ exp (-D.t*D.budget A + 4*D.t^2*D.loss A) := by
  induction A using Finset.induction_on with
  | empty =>
    simp [Z,expct,prodF,budget,loss,D.total]
  | @insert i a hi ih =>
    have H := mul_le_mul_of_nonneg_left (D.compare_hit hg a i hi) D.tn
    let v := -D.t*D.μ i + 4*D.t^2*D.costs i
    calc
      D.Z (insert i a) ≤ (v+1)*D.Z a := by
        rw [D.split hi]
        dsimp [v]
        linarith only [H]
      _ ≤ exp v*exp (-D.t*D.budget a+4*D.t^2*D.loss a) :=
        mul_le_mul (add_one_le_exp _) ih (D.z_pos a) (exp_pos _).le
      _ = _ := by
        unfold budget loss
        rw [← exp_add,sum_insert hi,sum_insert hi]
        dsimp [v]
        congr 1
        ring

omit [DecidableEq E] in
theorem small_exp (ht : D.t ≤ 1/2) (i : E) (w : Ω) :
    exp (-(D.t/(1-D.t))*D.x i w) ≤ 1-D.t*D.x i w := by
  have h₀ : 0 < 1-D.t := by linarith [D.tu]
  have h₁ : D.t*D.x i w ≤ D.t := mul_le_of_le_one_right D.tn (D.xu i w)
  let v := D.t/(1-D.t)*D.x i w
  have h₂ : 0 ≤ v := mul_nonneg (div_nonneg D.tn h₀.le) (D.xn i w)
  have h₃ := mul_le_mul_of_nonneg_right h₁ h₂
  have h₄ : v*(1-D.t) = D.t*D.x i w := by
    dsimp [v]
    field_simp
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  change 1 ≤ _ * exp v
  have h₅ := mul_le_mul_of_nonneg_left (add_one_le_exp v) (D.small i w)
  linarith

omit [DecidableEq E] in
theorem prod_floor (ht : D.t ≤ 1/2) (A : Finset E) (w : Ω) :
    exp (-(D.t/(1-D.t))*(∑ i ∈ A, D.x i w)) ≤ D.prodF A w := by
  rw [mul_sum,exp_sum]
  exact prod_le_prod (fun _ _ => (exp_pos _).le) (fun i _ => D.small_exp ht i w)

omit [DecidableEq E] in
theorem floor_event (ht : D.t ≤ 1/2) (A : Finset E) (r : ℝ) :
    exp (-(D.t/(1-D.t))*r) * D.probBelow A r ≤ D.Z A := by
  unfold probBelow Z expct
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  dsimp only
  split
  next h =>
    rw [mul_one,mul_comm _ (D.p w)]
    apply mul_le_mul_of_nonneg_left _ (D.pn w)
    apply le_trans _ (D.prod_floor ht A w)
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr
      (div_nonneg D.tn (by linarith [D.tu])))
  next =>
    simp only [mul_zero]
    exact mul_nonneg (D.pn w) (D.prod_pos _ _)

/-- A lower-tail bound with a sum over ordered pairs of dependent terms. -/
theorem finite_tail (ht : D.t ≤ 1/2) (hg : D.Good) (A : Finset E) (r : ℝ) :
    D.probBelow A r ≤ exp (-D.t*D.budget A + 4*D.t^2*D.loss A + D.t/(1-D.t)*r) := by
  apply le_of_mul_le_mul_left _ (exp_pos (-(D.t/(1-D.t))*r))
  rw [← exp_add]
  apply (D.floor_event ht A r).trans
  convert D.upper hg A using 2
  ring

theorem tail_fraction (ht₀ : D.t ≤ 1/2) (hg : D.Good) (A : Finset E) {δ C : ℝ}
    (h : D.loss A ≤ C*D.budget A) (h₃ : 0 ≤ δ) (hδ : δ ≤ 1)
    (ht : D.t*(4*C+2) ≤ δ/2) :
    D.probBelow A ((1-δ)*D.budget A) ≤ exp (-(δ/2)*D.t*D.budget A) := by
  have h₀ : 0 < 1-D.t := by linarith [D.tu]
  have h₁ : D.t/(1-D.t) ≤ D.t + 2*D.t^2 := by
    apply (div_le_iff₀ h₀).mpr
    linarith only [mul_le_mul_of_nonneg_right ht₀ (sq_nonneg D.t)]
  have h₂ : 0 ≤ D.budget A := sum_nonneg fun i _ => D.μ_pos i
  apply (D.finite_tail ht₀ hg _ _).trans
  apply exp_le_exp.mpr
  have h₄ := mul_le_mul_of_nonneg_left h (sq_nonneg D.t)
  have h₅ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sub_nonneg.mpr hδ) h₂)
  have h₆ := mul_le_mul_of_nonneg_right ht (mul_nonneg D.tn h₂)
  linarith only [h₄,h₅,h₆,mul_nonneg (sq_nonneg D.t) (mul_nonneg h₃ h₂)]

end Depend.Model

end Diamond
end Reveal
