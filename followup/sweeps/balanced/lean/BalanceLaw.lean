import Mathlib.Tactic.Choose
import BalanceGreedy

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {ι α : Type} [Fintype ι] [Fintype α]

theorem mix_total {m : ι → ℚ} {U : α → ι → ℚ}
    (ht : ∀ a, (∑ i, U a i) = ∑ i, m i) {c : α → ℚ} (hc : ∑ a, c a = 1) :
    (∑ i, col U c i) = ∑ i, m i := by
  unfold col
  rw [sum_comm]
  simp_rw [← mul_sum,ht]
  rw [← sum_mul,hc,one_mul]

variable [Nonempty ι] [DecidableEq ι]

/-- The finite pricing-to-law step, entirely over the rationals.
    Each row U a can itself be the mean of a floor/ceiling pair. -/
theorem law_of_prices {m : ι → ℚ} {U : α → ι → ℚ} {b τ : ℚ} {n : ℕ}
    (ht : ∀ a, (∑ i, U a i) = ∑ i, m i)
    (hb : 0 < b) (hτ : 0 < τ) (hsize : (Fintype.card ι : ℚ)*b = 1)
    (pp : ∀ j, price U (fun i => corner m τ b i j))
    (box : ∀ j a i, |corner m τ b i j - U a i| ≤ 1)
    (hn : (0:ℚ) < n) (hl : (Fintype.card ι : ℚ) ≤ n*(b/4*τ)^2) :
    ∃ z : α → ℚ, (∀ a, 0 ≤ z a) ∧ (∑ a, z a) = 1 ∧
      ∀ i, (∑ a, z a * U a i) = m i := by
  have approx := fun j => priced_average (pp j) (box j) hn (ε := b/4*τ) (mul_pos (div_pos hb (by norm_num)) hτ) hl
  choose c hc hs he using approx
  let A := fun i j => col U (c j) i
  have hc' : ∀ j, (∑ i, A i j) = ∑ i, m i := fun j => mix_total ht (hs j)
  have near : ∀ i j, |A i j - corner m τ b i j| ≤ b/4*τ := fun i j => he j i
  obtain ⟨x,hx,xs,h⟩ := exact_mix hb hτ hsize hc' near
  refine ⟨fun a => ∑ j, x j * c j a,?_,?_,?_⟩
  · intro a
    exact sum_nonneg fun j _ => mul_nonneg (hx j).le (hc j a)
  · rw [sum_comm]
    simp_rw [← mul_sum,hs,mul_one]
    exact xs
  intro i
  simp_rw [sum_mul]
  rw [sum_comm]
  refine Eq.trans ?_ (h i)
  apply sum_congr rfl
  intro j _
  unfold A col
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  ring

end Balance
