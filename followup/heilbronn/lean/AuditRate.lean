import HeilbronnRate

-- No project-defined predicates in this statement.
example : ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (Fin n × Fin n), S.card = n ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      Real.log n / 8 < ((((j.1.val : ℤ) - i.1.val) * ((k.2.val : ℤ) - i.2.val) -
        ((j.2.val : ℤ) - i.2.val) * ((k.1.val : ℤ) - i.1.val)).natAbs : ℝ) :=
  Heil.log_grid_existence

#print Heil.Site
#print Heil.area
#print Heil.Safe
#print Heil.detValues
#print Heil.minimumDet
#print Heil.score
#check Heil.log_grid_existence
#check Heil.score_log_eighth
#check Heil.score_rate_ratio
#check Heil.score_tendsto_of_rate
#check Heil.finite_fibres_of_rate
#print axioms Heil.RateRisk.eventually_badPairs
#print axioms Heil.RateRisk.harmonic_bound
#print axioms Heil.RateRisk.degree_of
#print axioms Heil.RateRisk.touches_card
#print axioms Heil.Rate.exceptional
#print axioms Heil.Rate.risk_moment
#print axioms Heil.Rate.loss_power
#print axioms Heil.Rate.loss
#print axioms Heil.Rate.aim_cost
#print axioms Heil.Rate.cut
#print axioms Heil.Rate.board_sharp
#print axioms Heil.Rate.pool_degree
#print axioms Heil.Rate.growth
#print axioms Heil.Risk.rate_B_le_R
#print axioms Heil.Risk.eventually_rate_nearRoom
#print axioms Heil.Mom.qCoeff_growth
#print axioms Heil.Mom.qBudget_rate
#print axioms Heil.Mom.haltCost_rate
#print axioms Heil.Mom.eventually_board_cross_rate
#print axioms Heil.Board.eventually_rateLineRoom
#print axioms Heil.Board.rate_line_loss
#print axioms Heil.Board.safe
#print axioms Heil.Average.joint
#print axioms Heil.Plan.tilted
#print axioms Heil.Plan.sample
#print axioms Heil.Plan.Reach.total_detect
#print axioms Heil.Board.joint_fine
#print axioms Heil.Risk.finish
#print axioms Heil.rate_parameters
#print axioms Heil.rate_safe
#print axioms Heil.log_grid_existence
#print axioms Heil.score_log_eighth
#print axioms Heil.score_rate_ratio
#print axioms Heil.score_tendsto_of_rate
#print axioms Heil.finite_fibres_of_rate
