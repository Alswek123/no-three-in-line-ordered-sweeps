import PoolRows

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

variable {n m r : ℕ} {g : Fin n → Fin r → Fin n}

theorem control (hm : m ≤ n) (hr : 30000 ≤ Real.log r) :
    (r:ℝ)^(n-m) / (r:ℝ)^n ≤
      Real.exp ((m:ℝ)*(Real.log (Real.log r) - Real.log r)) := by
  have rp : 0 < r := by have := Grid.big (n:=r) (by linarith); omega
  have pp : (0:ℝ) < (r:ℝ)^(n-m) := by positivity
  have pq : (0:ℝ) < (r:ℝ)^n := by positivity
  apply (Real.log_le_iff_le_exp (div_pos pp pq)).mp
  rw [Real.log_div pp.ne' pq.ne', Real.log_pow,Real.log_pow,Nat.cast_sub hm]
  linarith only [mul_nonneg (show 0 ≤ (m:ℝ) by positivity)
    (show 0 ≤ Real.log (Real.log r) by linarith [iterated_one hr])]

theorem one_slot (hr : 30000 ≤ Real.log r) (hm : 6 ≤ m) (hu : m ≤ n)
    (ht : 1000000 * (n:ℝ)^2 * Real.log (Real.log r) ≤ (m:ℝ)^2 * Real.log r)
    (hg : ∀ i, Function.Injective (g i)) :
    (((options g m).biUnion (fits g)).card:ℝ) / (r:ℝ)^n ≤
      Real.exp (-((m:ℝ)^3 * Real.log r / (120000 * (n:ℝ)^2))) := by
  calc
    _ ≤ ((options g m).card:ℝ)*(r:ℝ)^(n-m)/(r:ℝ)^n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast slot_count (m:=m) hg
    _ ≤ ((options g m).card:ℝ)*Real.exp ((m:ℝ)*(Real.log (Real.log r) - Real.log r)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (control hu hr) (by positivity)
    _ ≤ _ := by
      apply family_tail (by omega) hr hm (by omega) ht (pool_size g)
      intro T hT
      obtain ⟨a,b⟩ := mem_filter.mp hT
      exact ⟨((in_caps T).mp a).1,((in_caps T).mp a).2,b⟩

theorem random_rows : rowStatement := by
  intro n r m hr hm hu ht g h hg hh
  have c := (card_le_card (two_slots g h m)).trans (card_union_le _ _)
  have u : ((shifts g h (2*m)).card:ℝ) ≤
      (((options g m).biUnion (fits g)).card:ℝ) + (((options h m).biUnion (fits h)).card:ℝ) := by
    exact_mod_cast c
  have w := div_le_div_of_nonneg_right u (show 0 ≤ (r:ℝ)^n by positivity)
  rw [add_div] at w
  linarith only [w,one_slot hr hm hu ht hg,one_slot hr hm hu ht hh]

end Shuffle
end Reveal
