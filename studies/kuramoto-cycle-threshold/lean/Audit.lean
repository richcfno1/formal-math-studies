import Main

/-! Definitions, statements, and complete dependency reports. -/

-- Arc
#check PhaseLock.mean_angle
#check PhaseLock.half_cos
#check PhaseLock.arc_gain
#check PhaseLock.average_strict
#check PhaseLock.spread_weak

-- Flatten
#print PhaseLock.box
#print PhaseLock.angle
#print PhaseLock.spread
#print PhaseLock.Best
#check PhaseLock.best_exists
#print PhaseLock.replaceTwo
#check PhaseLock.update_sum
#check PhaseLock.replace_sum
#check PhaseLock.replacement
#check PhaseLock.free_unique

-- Spectrum
#print PhaseLock.tip
#print PhaseLock.level
#print PhaseLock.value
#check PhaseLock.level_bounds
#check PhaseLock.mass_identity
#check PhaseLock.sum_split
#check PhaseLock.flat_form
#check PhaseLock.flat_estimate
#check PhaseLock.profile_lower

-- Closure
#print PhaseLock.Load
#print PhaseLock.State
#print PhaseLock.Locked
#print PhaseLock.Robust
#print PhaseLock.turn
#print PhaseLock.upper
#check PhaseLock.flip_load
#check PhaseLock.upper_flip
#check PhaseLock.bounds_of_state
#check PhaseLock.state_unique
#check PhaseLock.closure_test

-- WorstCase
#print PhaseLock.score
#check PhaseLock.size_real
#check PhaseLock.pin_size
#check PhaseLock.card_limit
#check PhaseLock.score_lower
#check PhaseLock.score_witness
#check PhaseLock.robust_iff

-- Threshold
#print PhaseLock.tests
#check PhaseLock.tests_ne
#check PhaseLock.mem_tests
#print PhaseLock.margin
#check PhaseLock.margin_continuous
#check PhaseLock.margin_test
#check PhaseLock.margin_attained
#check PhaseLock.score_gain
#check PhaseLock.margin_gain
#check PhaseLock.zero_load
#check PhaseLock.symmetric_test
#check PhaseLock.robust_cap
#print PhaseLock.Threshold
#check PhaseLock.threshold_exists
#check PhaseLock.threshold_rule
#check PhaseLock.threshold_unique

-- Relaxation
#print PhaseLock.mix
#print PhaseLock.interval
#print PhaseLock.Minimum
#check PhaseLock.mix_continuous
#check PhaseLock.mix_minimum
#check PhaseLock.unpinned_scale
#check PhaseLock.relax_lower
#check PhaseLock.floor_test
#check PhaseLock.relax_bounds
#check PhaseLock.angle_budget
#check PhaseLock.all_sizes_test

-- Limit
#print PhaseLock.Uniform
#check PhaseLock.uniform_exists
#check PhaseLock.finite_error
#check PhaseLock.threshold_limit

-- Cap
#check PhaseLock.dilute
#check PhaseLock.zero_test_pos
#check PhaseLock.two_test_neg
#check PhaseLock.half_test
#check PhaseLock.cap_iff
#check PhaseLock.large_loss
#check PhaseLock.minimizer_nonzero

-- Tangent
#check PhaseLock.tangent_sin
#print PhaseLock.chordSafe
#check PhaseLock.mix_chord
#check PhaseLock.chord_test
#print PhaseLock.peak
#check PhaseLock.peak_extremal
#check PhaseLock.universal_test

-- Correction
#check PhaseLock.arc_control_pos
#check PhaseLock.arc_control
#check PhaseLock.score_control
#check PhaseLock.exact_correction
#check PhaseLock.finite_lower

-- Reversal
#print PhaseLock.sample
#print PhaseLock.turnDiff
#check PhaseLock.small_angle
#check PhaseLock.sample_diff
#check PhaseLock.sample_comparison
#check PhaseLock.five_six

-- RingModel
#print PhaseLock.edge
#print PhaseLock.net
#print PhaseLock.Primitive
#print PhaseLock.Cohesive
#print PhaseLock.LinearBox
#print PhaseLock.Guaranteed
#check PhaseLock.edge_sum
#check PhaseLock.net_sum
#check PhaseLock.primitive_edge
#check PhaseLock.constant_of_step
#check PhaseLock.net_iff
#check PhaseLock.zero_mean_unique
#check PhaseLock.locked_equiv
#check PhaseLock.guarantee_equiv
#check PhaseLock.phase_unique

-- Main
#check PhaseLock.threshold_unique_exists
#check PhaseLock.exact_guarantee
#check PhaseLock.all_rings
#check PhaseLock.cardinal_reversal
#check PhaseLock.threshold_reversal
#check PhaseLock.optimal_order

#print axioms PhaseLock.mean_angle
#print axioms PhaseLock.half_cos
#print axioms PhaseLock.arc_gain
#print axioms PhaseLock.average_strict
#print axioms PhaseLock.spread_weak
#print axioms PhaseLock.best_exists
#print axioms PhaseLock.update_sum
#print axioms PhaseLock.replace_sum
#print axioms PhaseLock.replacement
#print axioms PhaseLock.free_unique
#print axioms PhaseLock.level_bounds
#print axioms PhaseLock.mass_identity
#print axioms PhaseLock.sum_split
#print axioms PhaseLock.flat_form
#print axioms PhaseLock.flat_estimate
#print axioms PhaseLock.profile_lower
#print axioms PhaseLock.flip_load
#print axioms PhaseLock.upper_flip
#print axioms PhaseLock.bounds_of_state
#print axioms PhaseLock.state_unique
#print axioms PhaseLock.closure_test
#print axioms PhaseLock.size_real
#print axioms PhaseLock.pin_size
#print axioms PhaseLock.card_limit
#print axioms PhaseLock.score_lower
#print axioms PhaseLock.score_witness
#print axioms PhaseLock.robust_iff
#print axioms PhaseLock.tests_ne
#print axioms PhaseLock.mem_tests
#print axioms PhaseLock.margin_continuous
#print axioms PhaseLock.margin_test
#print axioms PhaseLock.margin_attained
#print axioms PhaseLock.score_gain
#print axioms PhaseLock.margin_gain
#print axioms PhaseLock.zero_load
#print axioms PhaseLock.symmetric_test
#print axioms PhaseLock.robust_cap
#print axioms PhaseLock.threshold_exists
#print axioms PhaseLock.threshold_rule
#print axioms PhaseLock.threshold_unique
#print axioms PhaseLock.mix_continuous
#print axioms PhaseLock.mix_minimum
#print axioms PhaseLock.unpinned_scale
#print axioms PhaseLock.relax_lower
#print axioms PhaseLock.floor_test
#print axioms PhaseLock.relax_bounds
#print axioms PhaseLock.angle_budget
#print axioms PhaseLock.all_sizes_test
#print axioms PhaseLock.uniform_exists
#print axioms PhaseLock.finite_error
#print axioms PhaseLock.threshold_limit
#print axioms PhaseLock.dilute
#print axioms PhaseLock.zero_test_pos
#print axioms PhaseLock.two_test_neg
#print axioms PhaseLock.half_test
#print axioms PhaseLock.cap_iff
#print axioms PhaseLock.large_loss
#print axioms PhaseLock.minimizer_nonzero
#print axioms PhaseLock.tangent_sin
#print axioms PhaseLock.mix_chord
#print axioms PhaseLock.chord_test
#print axioms PhaseLock.peak_extremal
#print axioms PhaseLock.universal_test
#print axioms PhaseLock.arc_control_pos
#print axioms PhaseLock.arc_control
#print axioms PhaseLock.score_control
#print axioms PhaseLock.exact_correction
#print axioms PhaseLock.finite_lower
#print axioms PhaseLock.small_angle
#print axioms PhaseLock.sample_diff
#print axioms PhaseLock.sample_comparison
#print axioms PhaseLock.five_six
#print axioms PhaseLock.edge_sum
#print axioms PhaseLock.net_sum
#print axioms PhaseLock.primitive_edge
#print axioms PhaseLock.constant_of_step
#print axioms PhaseLock.net_iff
#print axioms PhaseLock.zero_mean_unique
#print axioms PhaseLock.locked_equiv
#print axioms PhaseLock.guarantee_equiv
#print axioms PhaseLock.phase_unique
#print axioms PhaseLock.threshold_unique_exists
#print axioms PhaseLock.exact_guarantee
#print axioms PhaseLock.all_rings
#print axioms PhaseLock.cardinal_reversal
#print axioms PhaseLock.threshold_reversal
#print axioms PhaseLock.optimal_order
