import RankCubes
import RankClip

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! Rank weights in two interchangeable forms. The array of cuts u
is increasing from zero. The array of coefficients a decreases to zero. -/

def stack (n : ℕ) (a u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, (a i - a (i+1))*u (i+1)

variable {n : ℕ} {a u : ℕ → ℝ}

theorem parts (ha : a n = 0) (hu : u 0 = 0) :
    stack n a u = ∑ i ∈ range n, (u (i+1)-u i)*a i := by
  have t := sum_range_sub (fun i => a i*u i) n
  rw [ha,hu,zero_mul,mul_zero,sub_zero] at t
  unfold stack
  rw [← sub_eq_zero,← sum_sub_distrib]
  rw [← neg_zero, ← t, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem stack_pos (hd : ∀ i, i < n → a (i+1) ≤ a i)
    (hu : ∀ i, i < n → 0 ≤ u (i+1)) :
    0 ≤ stack n a u :=
  sum_nonneg fun i hi => mul_nonneg
    (sub_nonneg.mpr (hd i (mem_range.mp hi))) (hu i (mem_range.mp hi))

theorem stack_cube (ha : a n = 0) (hu : u 0 = 0)
    (hn : ∀ i, i < n → 0 ≤ a i)
    (hm : ∀ i, i < n → u i ≤ u (i+1))
    {x : ℝ} (hx : 0 ≤ x) (he : stack n a u = u n*x) :
    u n*x^3 ≤ stack n (fun i => a i^3) u := by
  have h : (fun i => a i^3) n = 0 := by simp [ha]
  rw [parts (a:=fun i => a i^3) (n:=n) h hu]
  rw [parts ha hu] at he
  apply mix_cube _ _ _ (fun i hi => hn i (mem_range.mp hi))
    (fun i hi => sub_nonneg.mpr (hm i (mem_range.mp hi))) _ he hx
  rw [sum_range_sub,hu,sub_zero]

theorem stack_compare {v : ℕ → ℝ}
    (hd : ∀ i, i < n → a (i+1) ≤ a i) {k : ℝ}
    (h : ∀ i, i < n → k*u (i+1) ≤ v (i+1)) :
    k * stack n a u ≤ stack n a v := by
  unfold stack
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi))
    (sub_nonneg.mpr (hd i (mem_range.mp hi)))

theorem gate_grow {p q k : ℝ} (hd : ∀ i, i < n → a (i+1) ≤ a i)
    (hu : ∀ i, i < n → 0 ≤ u (i+1))
    (hl : 0 ≤ k) (hh : k ≤ 1) (hp : k*p ≤ q) :
    k*stack n a (fun i => min p (u i)) ≤
    stack n a (fun i => min q (u i)) :=
  stack_compare hd fun i hi => min_partner (hu i hi) hl hh hp

end Ranked
end Reveal
