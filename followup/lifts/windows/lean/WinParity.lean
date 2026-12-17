import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! A parity boundary, its composition law, and the composition of edge signs. -/
variable {E V : Type*} [DecidableEq E] [DecidableEq V]

theorem delta_le (F G : Finset E) : (F ∆ G).card ≤ F.card + G.card := by
  apply le_trans _ (card_union_le F G)
  apply card_le_card
  intro i hi
  rw [mem_symmDiff] at hi
  rw [mem_union]
  exact hi.imp And.left And.left

theorem delta_single_add {i : E} {F : Finset E} (hi : i ∉ F) :
    ({i} : Finset E) ∆ F = insert i F := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mem_symmDiff, hi]
  · simp [mem_symmDiff, h]

theorem delta_single_erase {i : E} {F : Finset E} (hi : i ∈ F) :
    ({i} : Finset E) ∆ F = F.erase i := by
  have h : ({i} : Finset E) ∆ F.erase i = F :=
    (delta_single_add (not_mem_erase i F)).trans (insert_erase hi)
  exact (congrArg (fun s => ({i} : Finset E) ∆ s) h.symm).trans
    (symmDiff_symmDiff_cancel_left _ _)

def bd (A : E → Finset V) (F : Finset E) : Finset V :=
  F.fold (· ∆ ·) ∅ A

omit [DecidableEq E] in
@[simp] theorem bd_empty (A : E → Finset V) : bd A ∅ = ∅ := by
  simp [bd]

omit [DecidableEq E] in
@[simp] theorem bd_single (A : E → Finset V) (i : E) : bd A {i} = A i := by
  unfold bd
  rw [fold_singleton]
  exact symmDiff_bot _

theorem bd_insert (A : E → Finset V) {i : E} {F : Finset E} (hi : i ∉ F) :
    bd A (insert i F) = A i ∆ bd A F := by
  exact fold_insert hi

theorem bd_step (A : E → Finset V) (i : E) (F : Finset E) :
    bd A (({i} : Finset E) ∆ F) = A i ∆ bd A F := by
  by_cases hi : i ∈ F
  · have h : bd A F = A i ∆ bd A (F.erase i) := by
      simpa [insert_erase hi] using bd_insert A (not_mem_erase i F)
    rw [delta_single_erase hi, h, symmDiff_symmDiff_cancel_left]
  · rw [delta_single_add hi, bd_insert A hi]

theorem bd_delta (A : E → Finset V) (F G : Finset E) :
    bd A (F ∆ G) = bd A F ∆ bd A G := by
  induction F using Finset.induction_on with
  | empty =>
    rw [bd_empty, show (∅ : Finset E) = ⊥ from rfl, bot_symmDiff]
    exact (bot_symmDiff _).symm
  | @insert i S hi ih =>
    rw [← delta_single_add hi, symmDiff_assoc, bd_step, ih, bd_step, symmDiff_assoc]

theorem sign_step {s : E → ℝ} (hs : ∀ i, s i * s i = 1) (i : E) (F : Finset E) :
    ∏ j ∈ (({i} : Finset E) ∆ F), s j = s i * ∏ j ∈ F, s j := by
  by_cases hi : i ∈ F
  · have h : ∏ j ∈ F, s j = s i * ∏ j ∈ F.erase i, s j :=
      (mul_prod_erase F s hi).symm
    rw [delta_single_erase hi, h, ← mul_assoc, hs i, one_mul]
  · rw [delta_single_add hi, prod_insert hi]

theorem sign_delta {s : E → ℝ} (hs : ∀ i, s i * s i = 1) (F G : Finset E) :
    ∏ j ∈ F ∆ G, s j = (∏ j ∈ F, s j) * ∏ j ∈ G, s j := by
  induction F using Finset.induction_on with
  | empty =>
    rw [prod_empty, one_mul, show (∅ : Finset E) = ⊥ from rfl, bot_symmDiff]
  | @insert i S hi ih =>
    rw [← delta_single_add hi, symmDiff_assoc, sign_step hs, ih, sign_step hs, mul_assoc]

end Bundles
end Reveal
