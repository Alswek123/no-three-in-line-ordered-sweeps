import ArcProcess

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω] (K : List Ω → Law Ω)

/-- Multiply nonnegative bets along an adaptive history. -/
def accumulate (F : List Ω → Ω → ℝ) : List Ω → ℝ
  | [] => 1
  | i::v => accumulate F v * F v i

omit [Fintype Ω] in
theorem capital_nonneg (F : List Ω → Ω → ℝ) (h : ∀ v i, 0 ≤ F v i) (v : List Ω) :
    0 ≤ accumulate F v := by
  induction v with
  | nil => exact zero_le_one
  | cons i v ih => exact mul_nonneg ih (h v i)

theorem capital_bound (F : List Ω → Ω → ℝ) (h : ∀ v i, 0 ≤ F v i)
    (u : ∀ v, mean (K v) (F v) ≤ 1) (n : ℕ) :
    run K n [] (accumulate F) ≤ 1 := by
  apply process_bound K (V:=accumulate F)
  intro v
  simp only [accumulate,mean_mul]
  exact mul_le_of_le_one_right (capital_nonneg F h v) (u v)

theorem ticket {p : ℝ} (v : List Ω) (A : Ω → ℝ) (non : 0 ≤ p)
    (ok : mean (K v) A ≤ p) : mean (K v) (fun i => A i / p) ≤ 1 := by
  rw [mean_div]
  rcases non.eq_or_lt with eq|lt
  · simp [←eq]
  · exact (div_le_one lt).mpr ok

lemma mean_sum {J : Type} (s : Finset J) (F : J → Ω → ℝ) (P : Law Ω) :
    mean P (fun i => ∑ j ∈ s, F j i) = ∑ j ∈ s, mean P (F j) := by
  unfold mean
  simp_rw [mul_sum]
  rw [sum_comm]

lemma run_sum {J : Type} (s : Finset J) (F : J → List Ω → ℝ) (n : ℕ) (h : List Ω) :
    run K n h (fun v => ∑ j ∈ s, F j v) = ∑ j ∈ s, run K n h (F j) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [run,ih]
    exact mean_sum s (fun j i => run K n (i::h) (F j)) (K h)

/-- One test per possible output. Several paths may give the same output. -/
theorem output_count {J : Type} (s : Finset J)
    (F : J → List Ω → Ω → ℝ)
    (h : ∀ j ∈ s, ∀ v i, 0 ≤ F j v i)
    (u : ∀ j ∈ s, ∀ v, mean (K v) (F j v) ≤ 1)
    (n : ℕ) (E : List Ω → Prop) [DecidablePred E] {a : ℝ}
    (matchable : ∀ v, v.length = n → E v → ∃ j ∈ s, a ≤ accumulate (F j) v) :
    a * run K n [] (fun v => if E v then 1 else 0) ≤ s.card := by
  let G := fun j => accumulate (F j)
  have p : ∀ v j, j ∈ s → 0 ≤ G j v := fun v j hj => capital_nonneg _ (h j hj) v
  rw [←run_mul]
  calc
    _ ≤ run K n [] (fun v => ∑ j ∈ s, G j v) := by
      apply run_mono
      intro v hv
      simp only [List.length_nil,zero_add] at hv
      by_cases ev : E v
      · obtain ⟨j,hj,le⟩ := matchable v hv ev
        rw [if_pos ev,mul_one]
        exact le.trans (single_le_sum (f:=fun j => G j v) (p v) hj)
      · rw [if_neg ev,mul_zero]
        exact sum_nonneg (p v)
    _ = ∑ j ∈ s, run K n [] (G j) := run_sum K s G n []
    _ ≤ ∑ _j ∈ s, (1:ℝ) := sum_le_sum (fun j hj => capital_bound _ _ (h j hj) (u j hj) n)
    _ = s.card := by simp

end
end ArcColour
