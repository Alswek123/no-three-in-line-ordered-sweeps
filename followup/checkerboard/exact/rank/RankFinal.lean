import RankWeights
import RankProduct

/-! Signed identifiability and strict positivity for the original list. -/
namespace Board.Rank
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

/-- The scaled moment matrix on the given list is invertible. -/
theorem full_rank (r : Root) : IsUnit (profiles r) :=
  rank (invertible size_inv verified.ok) r

/-- The target equations on all continuous tests identify all 120 weights.
This equivalence imposes no positivity constraint on the competitor. -/
theorem unique_weights (r : Root) (w : Weights) :
    Fits r w ↔ w = supplied r := by
  constructor
  · intro h
    exact identified r (full_rank r) w _ h (supplied_fits r)
  · rintro rfl
    exact supplied_fits r

/-- No deletion from this particular list can be repaired by reweighting. -/
theorem indispensable (r : Root) :
    (∃ w, Fits r w) ∧ ∀ w, Fits r w → ∀ i, 0 < w i := by
  refine ⟨⟨_,supplied_fits r⟩,?_⟩
  intro w h i
  rw [(unique_weights r w).mp h]
  exact probability_pos r (entry i) (in_atoms i)

#print axioms Board.Rank.full_rank
#print axioms Board.Rank.unique_weights
#print axioms Board.Rank.indispensable

end
end Board.Rank
