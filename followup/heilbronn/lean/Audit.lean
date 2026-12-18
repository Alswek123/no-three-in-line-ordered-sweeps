import Heilbronn

-- Check the exact quantified claim without any project-specific definition in the type.
example : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (Fin n × Fin n), S.card = n ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      B < (((j.1.val : ℤ) - i.1.val) * ((k.2.val : ℤ) - i.2.val) -
        ((j.2.val : ℤ) - i.2.val) * ((k.1.val : ℤ) - i.1.val)).natAbs :=
  Heil.grid_existence

#print Heil.Site

#print Heil.area
#print Heil.Safe
#print Heil.detValues
#print Heil.minimumDet
#print Heil.score
#check Heil.grid_existence
#check Heil.score_tendsto
#check Heil.finite_fibres
#check Heil.no_recurrence
#print axioms Heil.eventually_badPairs
#print axioms Heil.badPairs_bound
#print axioms Heil.line_card_height
#print axioms Heil.lowPencil_card
#print axioms Heil.highPencil_four
#print axioms Heil.Risk.common_card
#print axioms Heil.Risk.vol_dual
#print axioms Heil.Mom.refined
#print axioms Heil.Mom.risk_moment
#print axioms Heil.Mom.guard_moment
#print axioms Heil.Book.disc_step
#print axioms Heil.average_exists
#print axioms Heil.Average.fair
#print axioms Heil.Average.paid
#print axioms Heil.Average.joint
#print axioms Heil.Plan.sample
#print axioms Heil.Plan.tilted
#print axioms Heil.Plan.Reach.shortfall
#print axioms Heil.Plan.Reach.total_detect
#print axioms Heil.Board.joint_coarse
#print axioms Heil.Board.joint_fine
#print axioms Heil.Board.joint_line
#print axioms Heil.Board.safe
#print axioms Heil.Board.line_loss
#print axioms Heil.Mom.stop_finite
#print axioms Heil.Mom.board_cross
#print axioms Heil.Risk.board_growth
#print axioms Heil.Risk.board_near
#print axioms Heil.Risk.board_finish
#print axioms Heil.eventually_parameters
#print axioms Heil.eventually_safe
#print axioms Heil.grid_existence
#print axioms Heil.score_tendsto
#print axioms Heil.finite_fibres
#print axioms Heil.no_recurrence
