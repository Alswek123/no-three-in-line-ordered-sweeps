import BalanceTrial

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000


/-- Quadratic barrier on a linear target. Failed discrepancy tests
    have cost at least one in the variable z. -/
theorem weighted_pass {b y z : ℚ} (hb : 0 < b) (hz : 0 ≤ z)
    (h : 1-y+b*y^2+z/b < 0) : 1 < y ∧ z < 1 := by
  constructor
  · linarith [mul_nonneg hb.le (sq_nonneg y),div_nonneg hz hb.le]
  · have t := mul_neg_of_pos_of_neg hb h
    rw [mul_add,mul_div_cancel₀ _ hb.ne'] at t
    nlinarith [sq_nonneg (b*y-1/2)]

/-- Equal expected total when the last point of an ordered list has
    a fractional inclusion probability. -/
theorem clip_mix {k n θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h : n ≤ k ∨ k+1 ≤ n) :
    (1-θ)*min n k + θ*min n (k+1) = min n (k+θ) := by
  rcases h with h|h
  · rw [min_eq_left h,min_eq_left (by linarith : n ≤ k+1),
      min_eq_left (by linarith : n ≤ k+θ)]
    ring
  · rw [min_eq_right (by linarith : k ≤ n),min_eq_right h,
      min_eq_right (by linarith : k+θ ≤ n)]
    ring

theorem large_prefix {m n M t d : ℚ} (ht : 0 < t) (htm : M/4 ≤ m)
    (hM : m ≤ M) (hd : d = M/(100*t))
    (h : (1+4/t)*m-10*d ≤ n) : m ≤ min n M := by
  apply le_min _ hM
  apply le_trans _ h
  have u : d = (M/100)/t := by rw [hd, div_div]
  rw [add_mul,one_mul,u,div_mul_eq_mul_div,← mul_div_assoc]
  have hle : 10*(M/100)/t ≤ 4*m/t := div_le_div_of_nonneg_right (by linarith) ht.le
  linarith

theorem small_prefix {n k θ : ℚ} (h : n ≤ k) (ht : 0 ≤ θ) :
    min n (k+θ) = n := min_eq_left (by linarith)

/-- Abel summation in a form that keeps the last level, which can be
    negative, separate from the nonnegative gaps. -/
theorem tail_identity {ι κ : Type} [Fintype ι] [Fintype κ]
    (u w f : ι → ℚ) (g : κ → ℚ) (B : κ → ι → ℚ) (c : ℚ)
    (h : ∀ i, w i = f i + c + ∑ j, g j * B j i) :
    (∑ i, w i * u i) =
      (∑ i, f i * u i) + c*(∑ i, u i) + ∑ j, g j * ∑ i, B j i * u i := by
  simp_rw [h,add_mul,sum_add_distrib,sum_mul]
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem sorted_price {ι κ : Type} [Fintype ι] [Fintype κ]
    {u w f : ι → ℚ} {g : κ → ℚ} {B : κ → ι → ℚ} {c : ℚ}
    (h : ∀ i, w i = f i + c + ∑ j, g j * B j i) (hg : ∀ j, 0 ≤ g j)
    (total : ∑ i, u i = 0) (heavy : 0 ≤ ∑ i, f i * u i)
    (good : ∀ j, 0 ≤ ∑ i, B j i * u i) :
    0 ≤ ∑ i, w i * u i := by
  rw [tail_identity u w f g B c h,total,mul_zero,add_zero]
  exact add_nonneg heavy (sum_nonneg (fun j _ => mul_nonneg (hg j) (good j)))

end Balance
