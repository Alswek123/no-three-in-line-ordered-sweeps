import Early

/-! Explicit bounded gaps in failure to attain the ordinary floor. -/
namespace Prellberg
open Board

/-- Every interval of 1933 consecutive positive side lengths contains a side
where both colours miss the usual floor, even with just four directions. -/
theorem bounded_gaps_four :
    ∃ z : ℝ, middleRoot z ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ n : ℕ, N ≤ n ∧ n < N+1933 ∧ Forced z n := by
  obtain ⟨r⟩ := rootExists
  obtain ⟨u,a⟩ := profileExists r
  exact ⟨_,root_order r,all_windows a⟩

/-- Stated directly for ordinary no-three-in-line subsets on either colour. -/
theorem bounded_gaps :
    ∃ z : ℝ, middleRoot z ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ n : ℕ, N ≤ n ∧ n < N+1933 ∧
        ∀ e : ℤ, (e=0 ∨ e=1) → (Dmono n e:ℤ)+1 ≤ ⌊(n:ℝ)*z⌋ := by
  obtain ⟨z,m,h⟩ := bounded_gaps_four
  refine ⟨z,m,fun N hn => ?_⟩
  obtain ⟨n,a,b,c⟩ := h N hn
  exact ⟨n,a,b,fun _ he => c.integral he⟩

theorem board1907 (e : ℤ) (he : e=0 ∨ e=1) : Dmono 1907 e ≤ 3006 := by
  obtain ⟨r⟩ := rootExists
  obtain ⟨u,a⟩ := profileExists r
  have h := (force_spot a spot1907).integral he
  have b : ⌊(1907:ℕ)*alpha r⌋ ≤ 3007 := by
    apply Int.le_of_lt_add_one
    rw [Int.floor_lt]
    norm_num
    linarith only [(alpha_range r).2]
  omega

#print axioms Prellberg.bounded_gaps_four
#print axioms Prellberg.bounded_gaps
#print axioms Prellberg.board1907
end Prellberg
