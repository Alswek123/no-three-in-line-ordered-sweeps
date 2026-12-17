import PairTransfer

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

/-! The pair-to-square comparison used in formula (20).
The difference of the Gram kernel and W need only be bounded on average.
This allows repeated sites and truncation of high probability atoms. -/
variable {V I : Type} [Fintype V]
  {a : V → ℝ} {b : V → V → ℝ} {η M : ℝ}

def statistic (p : V → ℝ) (W : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * (p y * W x y)

def prediction (p : V → ℝ) (f : I → V → ℝ) (i : I) : ℝ :=
  ∑ x, p x * f i x

def gram (s : Finset I) (z : I → ℝ) (f : I → V → ℝ) (x y : V) : ℝ :=
  ∑ i ∈ s, z i * f i x * f i y

theorem gram_formula (a : V → ℝ) (s : Finset I) (z : I → ℝ) (f : I → V → ℝ) :
    ∑ i ∈ s, z i * (prediction a f i)^2 = statistic a (gram s z f) := by
  unfold prediction statistic gram
  simp only [sq,mul_sum,sum_mul]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  ring

theorem expand_square (a : V → ℝ) (s : Finset I) (z g : I → ℝ) (f : I → V → ℝ) :
    (∑ i ∈ s, z i * (prediction a f i - g i)^2)
      + 2*(∑ i ∈ s, z i * g i * prediction a f i) - (∑ i ∈ s, z i * g i^2) =
    statistic a (gram s z f) := by
  rw [← gram_formula,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem predictive_square (h : PairLaw a b) (he : 0 < η) (hb : η ≤ 1/2)
    (s : Finset I) (z g : I → ℝ) (f : I → V → ℝ)
    (W : V → V → ℝ) (hw : ∀ x y, 0 ≤ W x y) (hm : ∀ x y, W x y ≤ M)
    (J : ℝ) (hj : statistic a (gram s z f) ≤ statistic a W + J) :
    η^2*(1-η)*((∑ i ∈ s, z i * (prediction a f i - g i)^2)
      + 2*(∑ i ∈ s, z i * g i * prediction a f i) - (∑ i ∈ s, z i * g i^2) - J) ≤
      η^2*(∑ x, ∑ y, a x * (b x y * W x y)) +
      (4*M)*(entropy a - ∑ x, a x * entropy (b x)) := by
  rw [expand_square]
  have hu : 0 ≤ η^2 * (1-η) := mul_nonneg (sq_nonneg _) (by linarith)
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hj) hu).trans
    (transfer h he hb W hw hm)

/-- Restrict the Gram kernel to pairs with different underlying sites. -/
theorem remove_diagonal {U : Type} [DecidableEq U] (site : V → U)
    (a : V → ℝ) (K : V → V → ℝ) :
    statistic a K =
    statistic a (fun x y => if site x = site y then 0 else K x y)
    + statistic a (fun x y => if site x = site y then K x y else 0) := by
  simp only [statistic,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases d : site x = site y <;> simp [d]

end Shuffle
end Reveal
