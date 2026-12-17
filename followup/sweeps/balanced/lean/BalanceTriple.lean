import BalanceTrial

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {ι : Type} [DecidableEq ι]

/-- Ordered distinct triples. The sweep lists each underlying triple
    in chronological order and pays for its six permutations. -/
def triple (s : Finset ι) (x : ι → ℚ) :=
  ∑ i ∈ s, x i * ∑ j ∈ s.erase i, x j * (∑ k ∈ (s.erase i).erase j, x k)

theorem triple_trigger {q : ℚ} {s : Finset ι} {x : ι → ℚ}
    (hq : 0 ≤ q) (h : q ≤ ∑ i ∈ s, x i)
    (hs : ∀ i ∈ s, 0 ≤ x i) (hb : ∀ i ∈ s, x i ≤ q/4) :
    (q/2)^3 ≤ triple s x := by
  have e : ∀ i ∈ s, 3*q/4 ≤ ∑ j ∈ s.erase i, x j := by
    intro i hi
    linarith [hb i hi, sum_erase_add s x hi]
  have p : ∀ i ∈ s, (q/2)^2 ≤ ∑ j ∈ s.erase i, x j *
      (∑ k ∈ (s.erase i).erase j, x k) := by
    intro i hi
    calc
      _ ≤ (∑ j ∈ s.erase i, x j)*(q/2) := by nlinarith [e i hi]
      _ = _ := sum_mul _ _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hjs := mem_of_mem_erase hj
        exact mul_le_mul_of_nonneg_left (by
          linarith [e i hi, hb j hjs, sum_erase_add (s.erase i) x hj]) (hs j hjs)
  calc
    _ ≤ (∑ i ∈ s, x i)*(q/2)^2 := by
      rw [show (q/2)^3 = q/2*(q/2)^2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (p i hi) (hs i hi)

theorem triple_mono {s : Finset ι} {x y : ι → ℚ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (h : ∀ i ∈ s, x i ≤ y i) :
    triple s x ≤ triple s y := by
  have hy := fun i hi => (hx i hi).trans (h i hi)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul (h i hi) _ _ (hy i hi)
  · apply sum_le_sum
    intro j hj
    apply mul_le_mul (h _ (mem_of_mem_erase hj)) _ _ (hy _ (mem_of_mem_erase hj))
    · exact sum_le_sum fun k hk => h k (mem_of_mem_erase (mem_of_mem_erase hk))
    · exact sum_nonneg fun k hk => hx k (mem_of_mem_erase (mem_of_mem_erase hk))
  · exact sum_nonneg fun j hj => mul_nonneg (hx j (mem_of_mem_erase hj))
      (sum_nonneg fun k hk => hx k (mem_of_mem_erase (mem_of_mem_erase hk)))

end Balance
