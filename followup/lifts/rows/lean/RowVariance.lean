import RowScale

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

theorem square_sum {α : Type} (s : Finset α) (w : α → ℝ) :
    (∑ i ∈ s, w i)^2 = ∑ i ∈ s, ∑ j ∈ s, w i * w j := by
  simp only [sq, ← Finset.mul_sum, ← Finset.sum_mul]

theorem variance_identity {α β : Type} (s : Finset α) (t : Finset β)
    (p : β → ℝ) (b : α → ℝ) (f : β → α → ℝ) :
    (∑ a ∈ t, p a * (∑ i ∈ s, b i * f a i)^2) =
      ∑ i ∈ s, ∑ j ∈ s, b i * b j * (∑ a ∈ t, p a * f a i * f a j) := by
  simp only [square_sum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun a _ => by ring))

theorem shared_bound {α : Type} (s : Finset α) (b : α → ℝ)
    (near : α → α → Prop) [DecidableRel near] (h : α → α → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i)
    {u v r : ℝ} (hu : 0 ≤ u)
    (huv : ∀ i ∈ s, ∀ j ∈ s, h i j ≤ v + if near i j then u else 0)
    (hn : ∀ i ∈ s, ∑ j ∈ s with near i j, b j ≤ r) :
    (∑ i ∈ s, ∑ j ∈ s, b i * b j * h i j) ≤
    (∑ i ∈ s, b i)^2 * v + (∑ i ∈ s, b i)*r*u := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (b i * b j * v + if near i j then b i * b j * u else 0) := by
      refine sum_le_sum (fun i hi => sum_le_sum (fun j hj => ?_))
      have hv := mul_le_mul_of_nonneg_left (huv i hi j hj) (mul_nonneg (hb i hi) (hb j hj))
      simpa only [mul_add, mul_ite, mul_zero] using hv
    _ ≤ _ := by
      simp only [sum_add_distrib, ← Finset.sum_filter, square_sum, Finset.sum_mul]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hn i hi) (hb i hi)) hu

theorem two_parts {z x y : ℝ} (h : |z| ≤ x + y) :
    z^2 ≤ 2*x^2+2*y^2 := by
  have h' : 0 ≤ x+y := le_trans (abs_nonneg z) h
  have hh := mul_self_le_mul_self (abs_nonneg z) h
  rw [← sq,sq_abs] at hh
  nlinarith [sq_nonneg (x-y)]

end RowPacking
