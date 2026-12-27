import Main

/-! Inspect the model, public claims and dependencies of every proof. -/

#print Patch.Above
#print Patch.Required
#print Patch.Plan
#print Patch.outflow
#print Patch.Balanced
#print Patch.Reversible
#print Patch.give
#print Patch.takeIn
#print Patch.Cuts
#print Patch.conduct
#print Patch.Habitat
#print Patch.growth
#print Patch.Steady
#print Patch.denom
#print Patch.step
#print Patch.state
#print Patch.Full
#print Patch.pad
#print Patch.segment
#print Patch.Endpoints
#print Patch.AvoidsZero
#print Patch.rate
#print Patch.score
#print Patch.window
#print Patch.bill
#print Patch.earned
#print Patch.spent
#print Patch.aggregate
#print Patch.price
#print Patch.exampleHabitat
#print Patch.rewards

#check Patch.match_levels
#check Patch.threshold_matching
#check Patch.necessary
#check Patch.cuts_plan
#check Patch.realize
#check Patch.realization
#check Patch.direct_realization
#check Patch.steady_box
#check Patch.steady_exists
#check Patch.comparison
#check Patch.steady_unique
#check Patch.state_cont
#check Patch.full_moves
#check Patch.interior_rate
#check Patch.accounting
#check Patch.active
#check Patch.lower_bound
#check Patch.equality
#check Patch.positive
#check Patch.pair_witness
#check Patch.failed_pair
#check Patch.perturb
#check Patch.obstruction
#check Patch.complete_cone
#check Patch.response_cone
#check Patch.strict_cone
#check Patch.interpolate
#check Patch.cost_pos
#check Patch.inside_window
#check Patch.realize_window
#check Patch.attainable_ratios
#check Patch.full_ratios
#check Patch.universal_increase
#check Patch.universal_decrease
#check Patch.gap_realized
#check Patch.gap_misses_pairs

-- Threshold
#print axioms Patch.match_levels
#print axioms Patch.threshold_matching

-- Network
#print axioms Patch.balanced_of_rev
#print axioms Patch.conservation
#print axioms Patch.split_net
#print axioms Patch.stationary_test
#print axioms Patch.necessary
#print axioms Patch.cuts_plan
#print axioms Patch.realize
#print axioms Patch.realization
#print axioms Patch.direct_realization

-- Steady
#print axioms Patch.denom_pos
#print axioms Patch.step_mono
#print axioms Patch.step_residual
#print axioms Patch.constant_flow
#print axioms Patch.steady_box
#print axioms Patch.steady_exists
#print axioms Patch.comparison
#print axioms Patch.steady_unique

-- Continuity
#print axioms Patch.state_spec
#print axioms Patch.scale_residual
#print axioms Patch.out_cont
#print axioms Patch.state_cont
#print axioms Patch.pad_rev
#print axioms Patch.pad_full
#print axioms Patch.segment_full
#print axioms Patch.full_moves

-- Accounting
#print axioms Patch.interior_rate
#print axioms Patch.local_value
#print axioms Patch.accounting
#print axioms Patch.active
#print axioms Patch.plan_of_state
#print axioms Patch.nonnegative
#print axioms Patch.lower_bound
#print axioms Patch.equality
#print axioms Patch.positive

-- Witness
#print axioms Patch.pair_root
#print axioms Patch.pair_witness
#print axioms Patch.failed_pair

-- Cone
#print axioms Patch.score_cont
#print axioms Patch.perturb
#print axioms Patch.obstruction
#print axioms Patch.complete_cone
#print axioms Patch.response_cone
#print axioms Patch.strict_cone
#print axioms Patch.opposite
#print axioms Patch.interpolate

-- Range
#print axioms Patch.left_test
#print axioms Patch.right_test
#print axioms Patch.price_identity
#print axioms Patch.cost_pos
#print axioms Patch.inside_window
#print axioms Patch.realize_window
#print axioms Patch.attainable_ratios
#print axioms Patch.full_ratios

-- Main
#print axioms Patch.aggregate_score
#print axioms Patch.universal_increase
#print axioms Patch.universal_decrease
#print axioms Patch.gap_realized
#print axioms Patch.gap_misses_pairs
