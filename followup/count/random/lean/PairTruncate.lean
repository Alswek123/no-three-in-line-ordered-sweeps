import InfoLoss

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

/-! Union of the two forbidden label patterns and its lower bound. -/
variable {a c r g δ : ℝ}

/-- Truncate the shared part first. Each exclusive mass can then be
reduced to meet its own total without exceeding the original mass. -/
theorem thin (hr : 0 ≤ r) (ha : r ≤ a) (hg : 0 ≤ g) :
    0 ≤ min r g ∧ 0 ≤ min a g - min r g ∧ min a g - min r g ≤ a-r := by
  refine ⟨le_min hr hg, sub_nonneg.mpr (min_le_min ha le_rfl), ?_⟩
  rcases le_total r g with h|h
  · rw [min_eq_left h]
    linarith only [min_le_left a g]
  · rw [min_eq_right h,min_eq_right (h.trans ha)]
    linarith

theorem exclusive_identity (a c r : ℝ) :
    (a+r)^3+(c+r)^3-r^3 =
      a^3+c^3+3*(a^2+c^2)*r+3*(a+c)*r^2+r^3 := by ring

theorem solo (ha : 0 ≤ a) (hg : 0 ≤ g) :
    g^3-3*g^2*max (g-a) 0 ≤ (min a g)^3 := by
  rcases le_total a g with h|h
  · rw [min_eq_left h,max_eq_left (by linarith : 0 ≤ g-a)]
    linarith only [mul_nonneg (sq_nonneg (a-g)) (show 0 ≤ a+2*g by positivity)]
  · rw [min_eq_right h,max_eq_right (by linarith : g-a ≤ 0)]
    simp

theorem shared (hr : 0 ≤ r) :
    (min r g)^3 ≤ g^2*r := by
  rcases le_total r g with h|h
  · rw [min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h 2) hr]
  · rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg g)]

def unionMass (a c r g : ℝ) : ℝ := (min a g)^3 + (min c g)^3 - (min r g)^3

/-- Formula (22) in the manuscript. -/
theorem overlap_line (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r) (hg : 0 ≤ g) :
    2*g^3-3*g^2*(max (g-a) 0 + max (g-c) 0)-g^2*r ≤ unionMass a c r g := by
  unfold unionMass
  linarith only [solo ha hg,solo hc hg,shared (g:=g) hr]

theorem quadratic_loss (a : ℝ) (hg : 0 ≤ g) (δ : ℝ) :
    12*δ*g^2*max (g-a) 0 ≤ 4*δ^2*g^3+9*g*(a-g)^2 := by
  rcases le_total a g with h|h
  · rw [max_eq_left (by linarith : 0 ≤ g-a)]
    linarith only [mul_nonneg hg (sq_nonneg (2*δ*g-3*(g-a)))]
  · rw [max_eq_right (by linarith : g-a ≤ 0),mul_zero]
    positivity

/-- Quadratic form of the bound, ready to sum against a line mass
square estimate. No division by a projection value is needed. -/
theorem overlap_rms (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hg : 0 ≤ g) (hd : 0 ≤ δ) :
    4*δ*(2*g^3-g^2*r-unionMass a c r g) ≤
      8*δ^2*g^3 + 9*g*((a-g)^2+(c-g)^2) := by
  linarith only [mul_le_mul_of_nonneg_left (overlap_line ha hc hr hg) hd,
    quadratic_loss a hg δ,quadratic_loss c hg δ]

theorem overlap_family {ι : Type} (s : Finset ι) (A C R G : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ A i ∧ 0 ≤ C i ∧ 0 ≤ R i ∧ 0 ≤ G i)
    (hd : 0 ≤ δ) :
    4*δ*(2*(∑ i ∈ s, G i^3) - (∑ i ∈ s, G i^2*R i) -
      ∑ i ∈ s, unionMass (A i) (C i) (R i) (G i)) ≤
    8*δ^2*(∑ i ∈ s, G i^3) +
      9*(∑ i ∈ s, G i*((A i-G i)^2+(C i-G i)^2)) := by
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hc,hr,hg⟩ := h i hi
  linarith only [overlap_rms ha hc hr hg hd]

end Shuffle
end Reveal
