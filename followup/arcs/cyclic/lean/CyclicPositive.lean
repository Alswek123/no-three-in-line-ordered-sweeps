import CyclicReduction

namespace CyclicTriples
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

private def list1 (x : ZMod 1) : ZMod 1 := match x.val with
  | _ => 0
private def back1 (x : ZMod 1) : ZMod 1 := match x.val with
  | _ => 0

theorem exception1 : ZeroCase 1 := by
  let P : Equiv.Perm (ZMod 1) := ⟨list1, back1, by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩
  refine ⟨P,?_⟩
  change Avoids list1
  unfold Avoids
  decide +kernel

private def list2 (x : ZMod 2) : ZMod 2 := match x.val with
  | 0 => 0
  | _ => 1
private def back2 (x : ZMod 2) : ZMod 2 := match x.val with
  | 0 => 0
  | _ => 1

theorem exception2 : ZeroCase 2 := by
  let P : Equiv.Perm (ZMod 2) := ⟨list2, back2, by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩
  refine ⟨P,?_⟩
  change Avoids list2
  unfold Avoids
  decide +kernel

private def list4 (x : ZMod 4) : ZMod 4 := match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 2
private def back4 (x : ZMod 4) : ZMod 4 := match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 2

theorem exception4 : ZeroCase 4 := by
  let P : Equiv.Perm (ZMod 4) := ⟨list4, back4, by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩
  refine ⟨P,?_⟩
  change Avoids list4
  unfold Avoids
  decide +kernel

private def list6 (x : ZMod 6) : ZMod 6 := match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | _ => 4
private def back6 (x : ZMod 6) : ZMod 6 := match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | _ => 4

theorem exception6 : ZeroCase 6 := by
  let P : Equiv.Perm (ZMod 6) := ⟨list6, back6, by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩
  refine ⟨P,?_⟩
  change Avoids list6
  unfold Avoids
  decide +kernel

private def list8 (x : ZMod 8) : ZMod 8 := match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | 4 => 5
  | 5 => 4
  | 6 => 2
  | _ => 6
private def back8 (x : ZMod 8) : ZMod 8 := match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | _ => 3

theorem exception8 : ZeroCase 8 := by
  let P : Equiv.Perm (ZMod 8) := ⟨list8, back8, by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩
  refine ⟨P,?_⟩
  change Avoids list8
  unfold Avoids
  decide +kernel

private def list12 (x : ZMod 12) : ZMod 12 := match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 9
  | 4 => 11
  | 5 => 6
  | 6 => 5
  | 7 => 10
  | 8 => 2
  | 9 => 4
  | 10 => 8
  | _ => 7
private def back12 (x : ZMod 12) : ZMod 12 := match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 8
  | 3 => 2
  | 4 => 9
  | 5 => 6
  | 6 => 5
  | 7 => 11
  | 8 => 10
  | 9 => 3
  | 10 => 7
  | _ => 4

theorem exception12 : ZeroCase 12 := by
  let P : Equiv.Perm (ZMod 12) := ⟨list12, back12, by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩
  refine ⟨P,?_⟩
  change Avoids list12
  unfold Avoids
  decide +kernel

theorem exception_has {n : ℕ} (h : Exceptions n) : ZeroCase n := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact exception1
  · exact exception2
  · exact exception4
  · exact exception6
  · exact exception8
  · exact exception12

theorem classification_of_core (c : CoreFree) : Classification :=
  fun _ pos => ⟨reduce_zero pos c, exception_has⟩

end CyclicTriples
