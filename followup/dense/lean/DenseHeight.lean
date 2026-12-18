import DenseBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs

namespace Dense
open Finset
noncomputable section
set_option maxHeartbeats 800000

/-- Both displacements contain the same parameter difference. -/
lemma row_height (P q x t u : ℕ) (hne : u ≠ t) :
    height (pt P q x t) (pt P q x u) =
      max q (t+u) / Nat.gcd q (t+u) := by
  have sqdist : Nat.dist (t^2) (u^2) = Nat.dist t u * (t+u) := by
    rw [← Nat.dist_add_add_right (t^2) (t*u) (u^2),
      show t^2+t*u = t*(t+u) by ring, show u^2+t*u = u*(t+u) by ring,
      Nat.dist_mul_right]
  simp only [height, pt, Nat.dist_add_add_left, Nat.dist_mul_left, sqdist]
  rw [Nat.mul_comm q (Nat.dist t u), Nat.mul_max_mul_left, Nat.gcd_mul_left,
    Nat.mul_div_mul_left _ _ (Nat.dist_pos_of_ne hne.symm)]

/-- The translate of [1,q] by t represents each residue exactly once. -/
lemma sum_gcd_shift (q t : ℕ) (ht : t ∈ Icc 1 q) :
    (∑ u ∈ Icc 1 q, (Nat.gcd q (t+u) : ℝ)) =
      ∑ s ∈ Icc 1 q, (Nat.gcd q s : ℝ) := by
  rw [mem_Icc] at ht
  refine sum_bij' (fun u _ => if t+u ≤ q then t+u else t+u-q)
    (fun s _ => if t < s then s-t else q+s-t) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_Icc] at hu ⊢
    dsimp only
    split <;> omega
  · intro s hs
    rw [mem_Icc] at hs ⊢
    dsimp only
    split <;> omega
  · intro u hu
    rw [mem_Icc] at hu
    dsimp only
    split_ifs <;> omega
  · intro s hs
    rw [mem_Icc] at hs
    dsimp only
    split_ifs <;> omega
  · intro u _
    dsimp only
    split
    · rfl
    · exact congrArg Nat.cast (Nat.gcd_sub_self_right (by omega)).symm

lemma inverse_slope (q t u : ℕ) (hq : 0 < q) (ht : t ≤ q) (hu : u ≤ q) :
    (Nat.gcd q (t+u) : ℝ) / q ≤
      2 * (((max q (t+u) / Nat.gcd q (t+u) : ℕ) : ℝ)⁻¹) := by
  let g := Nat.gcd q (t+u)
  let h := max q (t+u) / g
  have dvd : g ∣ max q (t+u) := by
    rcases le_total q (t+u) with h|h
    · rw [max_eq_right h]
      exact Nat.gcd_dvd_right _ _
    · rw [max_eq_left h]
      exact Nat.gcd_dvd_left _ _
  have he : h * g = max q (t+u) := Nat.div_mul_cancel dvd
  have hpos : 0 < h := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, zero_mul] at he
    omega
  have hreal : (0:ℝ) < h := by exact_mod_cast hpos
  have qreal : (0:ℝ) < q := by exact_mod_cast hq
  change (g:ℝ) / q ≤ 2 * (h:ℝ)⁻¹
  rw [← div_eq_mul_inv, div_le_div_iff₀ qreal hreal]
  exact_mod_cast (show g * h ≤ 2 * q by rw [Nat.mul_comm g, he]; omega)

lemma row_diagonal (P q x t : ℕ) :
    weight (pt P q x t) (pt P q x t) = 0 := by
  simp [weight,height]

/-- The diagonal has weight zero and costs at most one term of the
translated gcd average. No primality of the centre modulus is needed. -/
theorem row_lower (P q x t : ℕ) (ht : t ∈ Icc 1 q) :
    (R q - 1) / 2 ≤ ∑ u ∈ Icc 1 q, weight (pt P q x t) (pt P q x u) := by
  have hq : 0 < q := (mem_Icc.mp ht).1.trans (mem_Icc.mp ht).2
  have each (u : ℕ) (hu : u ∈ Icc 1 q) :
      (Nat.gcd q (t+u) : ℝ) / q ≤
        2 * weight (pt P q x t) (pt P q x u) + if u = t then 1 else 0 := by
    by_cases h : u = t
    · subst u
      rw [row_diagonal, mul_zero, zero_add, if_pos rfl]
      exact (div_le_one (by exact_mod_cast hq)).mpr (by exact_mod_cast Nat.gcd_le_left _ hq)
    · rw [if_neg h, add_zero, weight, row_height _ _ _ _ _ h]
      exact inverse_slope q t u hq (mem_Icc.mp ht).2 (mem_Icc.mp hu).2
  have total := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq' _ t (fun _ => (1:ℝ)), if_pos ht] at total
  simp only [div_eq_mul_inv, ← sum_mul, sum_gcd_shift q t ht] at total
  rw [← div_eq_mul_inv] at total
  unfold R
  linarith only [total]

end
end Dense
