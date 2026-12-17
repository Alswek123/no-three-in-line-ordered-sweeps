import RowScale

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

theorem exists_small {α : Type} (s : Finset α) (p g : α → ℝ) {z : ℝ}
    (hp : ∀ a ∈ s, 0 ≤ p a) (hs : ∑ a ∈ s, p a = 1)
    (he : ∑ a ∈ s, p a * g a ≤ z) : ∃ a ∈ s, 0 < p a ∧ g a ≤ z := by
  by_contra! bad
  obtain ⟨a,ha,hpa⟩ : ∃ a ∈ s, 0 < p a := by
    by_contra! h
    have heq := sum_nonpos h
    linarith
  have hlt : (∑ a ∈ s, p a * z) < ∑ a ∈ s, p a * g a := by
    apply sum_lt_sum
    · intro i hi
      rcases (hp i hi).eq_or_lt with h|h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (bad i hi h).le h.le
    · exact ⟨a,ha,mul_lt_mul_of_pos_left (bad a ha hpa) hpa⟩
  rw [← sum_mul,hs,one_mul] at hlt
  exact (not_lt_of_ge he) hlt

theorem normaliser {α : Type} (s : Finset α) (p x : α → ℝ)
    (hs : ∑ a ∈ s, p a = 1) :
    (∑ a ∈ s, p a * quad (x a)) =
      1 + (∑ a ∈ s, p a * x a) + (∑ a ∈ s, p a * x a ^ 2) := by
  simp only [quad, mul_add,mul_one, sum_add_distrib, hs]

theorem finite_choice {α β : Type} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hs : ∑ a ∈ s, p a = 1)
    (b : Finset β) (c : β → ℝ) (x : β → α → ℝ) :
    ∃ a ∈ s, 0 < p a ∧
       ∑ i ∈ b, c i * (quad (x i a) / ∑ z ∈ s, p z * quad (x i z)) ≤ ∑ i ∈ b, c i := by
  obtain ⟨u,hu,pu⟩ := exists_small s p (fun _ => 0) (z := 0) hp hs (by simp)
  have hh (i : β) : 0 < ∑ z ∈ s, p z * quad (x i z) := by
    exact sum_pos' (fun z hz => mul_nonneg (hp _ hz) (quad_pos _).le)
      ⟨u,hu,mul_pos pu.1 (quad_pos _)⟩
  apply exists_small s p _ hp hs
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  let d := ∑ z ∈ s, p z * quad (x i z)
  calc
    (∑ a ∈ s, p a * (c i * (quad (x i a) / d))) =
         ∑ a ∈ s, (p a * quad (x i a)) * (c i / d) :=
            Finset.sum_congr rfl (fun a _ => by ring)
    _ = c i := by
      rw [← sum_mul]
      change d * (c i / d) = c i
      exact mul_div_cancel₀ _ (hh i).ne'

end RowPacking
