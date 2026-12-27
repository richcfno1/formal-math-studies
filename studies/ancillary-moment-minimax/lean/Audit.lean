import Main

/-! Print definitions, statements and the dependencies of every declaration. -/

#print Ancillary.mean
#print Ancillary.risk
#print Ancillary.line
#print Ancillary.cap
#print Ancillary.shrink
#print Ancillary.centre
#print Ancillary.edge
#print Ancillary.op
#print Ancillary.diff
#print Ancillary.bias
#print Ancillary.penalty
#print Ancillary.Below
#print Ancillary.Feasible
#print Ancillary.mix
#print Ancillary.curve
#print Ancillary.Balance
#print Ancillary.tiltGap
#print Ancillary.residual
#print Ancillary.Law
#print Ancillary.pay
#print Ancillary.Controls
#print Ancillary.Achieves
#print Ancillary.P
#print Ancillary.Q
#print Ancillary.clip
#print Ancillary.Optimal
#print Ancillary.Disclosed
#print Ancillary.nodes
#print Ancillary.lag
#print Ancillary.rows
#print Ancillary.Moments
#print Ancillary.disc
#print Ancillary.denom
#print Ancillary.first
#print Ancillary.second
#print Ancillary.passes
#print Ancillary.transition
#print Ancillary.cutoff
#print Ancillary.Acceptable
#print Ancillary.extras
#print Ancillary.lowWeights
#print Ancillary.highWeights

#check Ancillary.mean_const
#check Ancillary.mean_add
#check Ancillary.mean_scale
#check Ancillary.mean_congr
#check Ancillary.mean_nonneg
#check Ancillary.mean_pos
#check Ancillary.risk_congr
#check Ancillary.risk_nonneg
#check Ancillary.quadratic
#check Ancillary.risk_line
#check Ancillary.shrink_risk
#check Ancillary.shrink_support
#check Ancillary.left_test
#check Ancillary.principle
#check Ancillary.score_derivative
#check Ancillary.bias_diff
#check Ancillary.bias_score
#check Ancillary.risk_split
#check Ancillary.penalty_nonneg
#check Ancillary.penalty_zero
#check Ancillary.tilt
#check Ancillary.compare_caps
#check Ancillary.dual_bound
#check Ancillary.below_line
#check Ancillary.below_feasible
#check Ancillary.bias_bound
#check Ancillary.line_exists
#check Ancillary.feasible_iff
#check Ancillary.sqrt_iff
#check Ancillary.mix_cap
#check Ancillary.mix_diff
#check Ancillary.mix_op
#check Ancillary.mix_add
#check Ancillary.mix_nonneg
#check Ancillary.equalizer
#check Ancillary.anchor_split
#check Ancillary.anchor_comparison
#check Ancillary.gap_eq
#check Ancillary.local_gap
#check Ancillary.gap_mono
#check Ancillary.calibration_unique
#check Ancillary.calibration
#check Ancillary.pay_eq
#check Ancillary.pay_moment
#check Ancillary.total_mass
#check Ancillary.pay_zero
#check Ancillary.zero_law
#check Ancillary.small_move
#check Ancillary.budget_iff
#check Ancillary.lower_rigidity
#check Ancillary.value_lower
#check Ancillary.controls_iff
#check Ancillary.extension_iff
#check Ancillary.finite_test
#check Ancillary.clip_mem
#check Ancillary.clip_risk
#check Ancillary.risk_continuous
#check Ancillary.controls_clip
#check Ancillary.zero_controls
#check Ancillary.closed_controls
#check Ancillary.optimum_exists
#check Ancillary.optimal_iff
#check Ancillary.strict_gap
#check Ancillary.mix_joint
#check Ancillary.mix_linear
#check Ancillary.mix_mono
#check Ancillary.disclosed_lower
#check Ancillary.disclosed_upper
#check Ancillary.tangent
#check Ancillary.positive_menu
#check Ancillary.three
#check Ancillary.node_pos
#check Ancillary.lag_sum
#check Ancillary.lag_one
#check Ancillary.lag_two
#check Ancillary.node_rigid
#check Ancillary.moments_iff
#check Ancillary.reciprocal_gap
#check Ancillary.moments_disclosed
#check Ancillary.calibration_range
#check Ancillary.discriminant_iff
#check Ancillary.denom_pos
#check Ancillary.scaled_first
#check Ancillary.scaled_second
#check Ancillary.passes_iff
#check Ancillary.size_4
#check Ancillary.size_5
#check Ancillary.size_6
#check Ancillary.size_large
#check Ancillary.power_gap
#check Ancillary.transition_decreases
#check Ancillary.unique_cutoff
#check Ancillary.cutoff_spec
#check Ancillary.cutoff_iff
#check Ancillary.cutoff_bounds
#check Ancillary.passes_classified
#check Ancillary.threshold_iff
#check Ancillary.moment_game
#check Ancillary.dichotomy
#check Ancillary.test_tuning
#check Ancillary.centre_shortfall
#check Ancillary.forced_improvement
#check Ancillary.extras_min
#check Ancillary.six_success
#check Ancillary.six_gap
#check Ancillary.positive_failed_caps

#print axioms Ancillary.mean
#print axioms Ancillary.risk
#print axioms Ancillary.mean_const
#print axioms Ancillary.mean_add
#print axioms Ancillary.mean_scale
#print axioms Ancillary.mean_congr
#print axioms Ancillary.mean_nonneg
#print axioms Ancillary.mean_pos
#print axioms Ancillary.risk_congr
#print axioms Ancillary.risk_nonneg
#print axioms Ancillary.line
#print axioms Ancillary.cap
#print axioms Ancillary.quadratic
#print axioms Ancillary.risk_line
#print axioms Ancillary.shrink
#print axioms Ancillary.centre
#print axioms Ancillary.edge
#print axioms Ancillary.shrink_risk
#print axioms Ancillary.shrink_support
#print axioms Ancillary.op
#print axioms Ancillary.left_test
#print axioms Ancillary.principle
#print axioms Ancillary.score_derivative
#print axioms Ancillary.diff
#print axioms Ancillary.bias
#print axioms Ancillary.penalty
#print axioms Ancillary.bias_diff
#print axioms Ancillary.bias_score
#print axioms Ancillary.risk_split
#print axioms Ancillary.penalty_nonneg
#print axioms Ancillary.penalty_zero
#print axioms Ancillary.tilt
#print axioms Ancillary.compare_caps
#print axioms Ancillary.Below
#print axioms Ancillary.dual_bound
#print axioms Ancillary.below_line
#print axioms Ancillary.Feasible
#print axioms Ancillary.below_feasible
#print axioms Ancillary.bias_bound
#print axioms Ancillary.line_exists
#print axioms Ancillary.feasible_iff
#print axioms Ancillary.sqrt_iff
#print axioms Ancillary.mix
#print axioms Ancillary.curve
#print axioms Ancillary.Balance
#print axioms Ancillary.mix_cap
#print axioms Ancillary.mix_diff
#print axioms Ancillary.mix_op
#print axioms Ancillary.mix_add
#print axioms Ancillary.mix_nonneg
#print axioms Ancillary.equalizer
#print axioms Ancillary.anchor_split
#print axioms Ancillary.anchor_comparison
#print axioms Ancillary.tiltGap
#print axioms Ancillary.gap_eq
#print axioms Ancillary.local_gap
#print axioms Ancillary.gap_mono
#print axioms Ancillary.calibration_unique
#print axioms Ancillary.calibration
#print axioms Ancillary.residual
#print axioms Ancillary.Law
#print axioms Ancillary.pay
#print axioms Ancillary.pay_eq
#print axioms Ancillary.pay_moment
#print axioms Ancillary.total_mass
#print axioms Ancillary.pay_zero
#print axioms Ancillary.zero_law
#print axioms Ancillary.small_move
#print axioms Ancillary.budget_iff
#print axioms Ancillary.Controls
#print axioms Ancillary.Achieves
#print axioms Ancillary.lower_rigidity
#print axioms Ancillary.value_lower
#print axioms Ancillary.P
#print axioms Ancillary.Q
#print axioms Ancillary.controls_iff
#print axioms Ancillary.extension_iff
#print axioms Ancillary.finite_test
#print axioms Ancillary.clip
#print axioms Ancillary.clip_mem
#print axioms Ancillary.clip_risk
#print axioms Ancillary.risk_continuous
#print axioms Ancillary.controls_clip
#print axioms Ancillary.zero_controls
#print axioms Ancillary.closed_controls
#print axioms Ancillary.Optimal
#print axioms Ancillary.optimum_exists
#print axioms Ancillary.optimal_iff
#print axioms Ancillary.strict_gap
#print axioms Ancillary.Disclosed
#print axioms Ancillary.mix_joint
#print axioms Ancillary.mix_linear
#print axioms Ancillary.mix_mono
#print axioms Ancillary.disclosed_lower
#print axioms Ancillary.disclosed_upper
#print axioms Ancillary.tangent
#print axioms Ancillary.positive_menu
#print axioms Ancillary.nodes
#print axioms Ancillary.lag
#print axioms Ancillary.rows
#print axioms Ancillary.three
#print axioms Ancillary.node_pos
#print axioms Ancillary.lag_sum
#print axioms Ancillary.lag_one
#print axioms Ancillary.lag_two
#print axioms Ancillary.node_rigid
#print axioms Ancillary.Moments
#print axioms Ancillary.moments_iff
#print axioms Ancillary.reciprocal_gap
#print axioms Ancillary.moments_disclosed
#print axioms Ancillary.calibration_range
#print axioms Ancillary.disc
#print axioms Ancillary.discriminant_iff
#print axioms Ancillary.denom
#print axioms Ancillary.first
#print axioms Ancillary.second
#print axioms Ancillary.denom_pos
#print axioms Ancillary.scaled_first
#print axioms Ancillary.scaled_second
#print axioms Ancillary.passes
#print axioms Ancillary.passes_iff
#print axioms Ancillary.transition
#print axioms Ancillary.size_4
#print axioms Ancillary.size_5
#print axioms Ancillary.size_6
#print axioms Ancillary.size_large
#print axioms Ancillary.power_gap
#print axioms Ancillary.transition_decreases
#print axioms Ancillary.unique_cutoff
#print axioms Ancillary.cutoff
#print axioms Ancillary.cutoff_spec
#print axioms Ancillary.cutoff_iff
#print axioms Ancillary.cutoff_bounds
#print axioms Ancillary.passes_classified
#print axioms Ancillary.Acceptable
#print axioms Ancillary.threshold_iff
#print axioms Ancillary.moment_game
#print axioms Ancillary.dichotomy
#print axioms Ancillary.test_tuning
#print axioms Ancillary.centre_shortfall
#print axioms Ancillary.forced_improvement
#print axioms Ancillary.extras
#print axioms Ancillary.lowWeights
#print axioms Ancillary.highWeights
#print axioms Ancillary.extras_min
#print axioms Ancillary.six_success
#print axioms Ancillary.six_gap
#print axioms Ancillary.positive_failed_caps
