import RowNine

namespace RowPacking

set_option maxHeartbeats 5400000
set_option maxRecDepth 6000
open Finset

theorem integer_bound {S : Finset Point} (hs : S ⊆ board) (hl : Legal S) :
    S.card ≤ 6 := by
  rw [← total_weight S points distinct hs]
  simp only [points,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have w0 := wt_le S (0,0)
  have w1 := wt_le S (1,7)
  have w2 := wt_le S (2,4)
  have w3 := wt_le S (3,1)
  have w4 := wt_le S (4,6)
  have w5 := wt_le S (5,3)
  have w6 := wt_le S (6,2)
  have w7 := wt_le S (7,5)
  have w8 := wt_le S (8,8)
  have t0 := hit_le hl (show hit (0,0) (3,1) (6,2) = true by decide +kernel)
  have t1 := hit_le hl (show hit (1,7) (2,4) (3,1) = true by decide +kernel)
  have t2 := hit_le hl (show hit (1,7) (4,6) (7,5) = true by decide +kernel)
  have t3 := hit_le hl (show hit (1,7) (5,3) (6,2) = true by decide +kernel)
  have t4 := hit_le hl (show hit (3,1) (5,3) (7,5) = true by decide +kernel)
  have t5 := hit_le hl (show hit (6,2) (7,5) (8,8) = true by decide +kernel)
  omega

theorem fractional_bound {w : Point → ℝ} (h : Feasible board w) :
    (∑ p ∈ board, w p) ≤ 7 := by
  rw [board, List.sum_toFinset _ distinct]
  simp only [points,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have p0 : (0,0) ∈ board := by decide +kernel
  have p1 : (1,7) ∈ board := by decide +kernel
  have p2 : (2,4) ∈ board := by decide +kernel
  have p3 : (3,1) ∈ board := by decide +kernel
  have p4 : (4,6) ∈ board := by decide +kernel
  have p5 : (5,3) ∈ board := by decide +kernel
  have p6 : (6,2) ∈ board := by decide +kernel
  have p7 : (7,5) ∈ board := by decide +kernel
  have p8 : (8,8) ∈ board := by decide +kernel
  have t1 := cap_three h (show hit (1,7) (2,4) (3,1) = true by decide +kernel) p1 p2 p3
  have t3 := cap_three h (show hit (1,7) (5,3) (6,2) = true by decide +kernel) p1 p5 p6
  have t4 := cap_three h (show hit (3,1) (5,3) (7,5) = true by decide +kernel) p3 p5 p7
  have t5 := cap_three h (show hit (6,2) (7,5) (8,8) = true by decide +kernel) p6 p7 p8
  linarith only [t1,t3,t4,t5,(h.1 _ p0).2,(h.1 _ p2).2,(h.1 _ p4).2,(h.1 _ p8).2]

theorem exact_nine :
    board.card = 9 ∧ board.image Prod.fst = range 9 ∧ board.image Prod.snd = range 9 ∧
    (∀ p ∈ board, p.1 < 9 ∧ p.2 < 9 ∧ (p.1 + p.2) % 2 = 0) ∧
    (∃ S ⊆ board, Legal S ∧ S.card = 6) ∧
    (∀ S ⊆ board, Legal S → S.card ≤ 6) ∧
    (∃ w : Point → ℝ, Feasible board w ∧ (∑ p ∈ board, w p) = 7) ∧
    (∀ w : Point → ℝ, Feasible board w → (∑ p ∈ board, w p) ≤ 7) :=
  ⟨size, proj_first, proj_second, monochrome, ⟨picks, in_board, pick_free, pick_size⟩,
    fun _ hs hl => integer_bound hs hl, ⟨_, to_lp cost_test, lp_sum⟩,
    fun _ h => fractional_bound h⟩

end RowPacking
