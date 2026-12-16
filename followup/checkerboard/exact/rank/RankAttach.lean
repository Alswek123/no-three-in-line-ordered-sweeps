import RankInverse

/-! Verify every row of the product against the appropriate unit vector. -/
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem attach {xs ys : List Atom} {i : Nat}
    (a : block inverse i xs = true) (b : block inverse (i+xs.length) ys = true) :
    block inverse i (xs ++ ys) = true := by
  induction xs generalizing i with
  | nil => simpa using b
  | cons x xs ih =>
    rw [block,Bool.and_eq_true] at a
    rw [List.cons_append,block,Bool.and_eq_true]
    refine ⟨a.1,ih a.2 ?_⟩
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at b
    exact b

end Board.Rank
