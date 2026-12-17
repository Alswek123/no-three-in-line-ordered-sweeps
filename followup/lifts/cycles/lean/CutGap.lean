import CutPrice
import CutResult
import CutLP

namespace CutBoard

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

open Finset

noncomputable def halfMass (p : Point) : ℝ := (cost p : ℝ) / 2

theorem attainable : Feasible board halfMass := by
  constructor
  · intro p _
    unfold halfMass cost
    split <;> norm_num
  · intro T ht hf
    have he : (∑ p ∈ T, (cost p : ℝ)) ≤ 4 := by exact_mod_cast cost_capacity T ht hf
    simp only [halfMass, div_eq_mul_inv, ← Finset.sum_mul]
    linarith

theorem half_sum : (∑ p ∈ board, halfMass p) = 108 := by
  have h : ∑ p ∈ board, cost p = 216 := by
    rw [board, List.sum_toFinset _ distinct_board, mass_total]
  have hh : (∑ p ∈ board, (cost p : ℝ)) = 216 := by exact_mod_cast h
  simp only [halfMass, div_eq_mul_inv, ← Finset.sum_mul, hh]
  norm_num

theorem upper_fractional {w : Point → ℝ} (hw : Feasible board w) :
    (∑ p ∈ board, w p) ≤ 108 := by
  have hh := all_caps hw valid_blocks (fun p hp => List.mem_toFinset.mpr hp)
  have hl : catalogue.length = 18 := rfl
  rw [board,List.sum_toFinset _ distinct_board]
  rw [hl] at hh
  norm_num at hh
  exact hh

theorem exact_gap :
    board.card = 144 ∧
    (∀ p ∈ board, p.1 < 485 ∧ p.2 < 485 ∧ (p.1+p.2) % 2 = 0) ∧
    (∃ S ⊆ board, Legal S ∧ S.card = 107) ∧
    (∀ S ⊆ board, Legal S → S.card ≤ 107) ∧
    (∃ w : Point → ℝ, Feasible board w ∧ (∑ p ∈ board, w p) = 108) ∧
    (∀ w : Point → ℝ, Feasible board w → (∑ p ∈ board, w p) ≤ 108) :=
  ⟨board_card, valid_board, exact_board.2.2.1, exact_board.2.2.2,
    ⟨halfMass, attainable, half_sum⟩,fun _ h => upper_fractional h⟩

end CutBoard
