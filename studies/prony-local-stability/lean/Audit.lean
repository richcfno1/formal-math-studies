import Main

/-! Definitions, result types and the dependency audit of every named proof. -/

#print Prony.form
#print Prony.PD
#print Prony.lower
#print Prony.upper
#print Prony.Alt
#print Prony.Rule
#print Prony.momentMatrix
#print Prony.value
#print Prony.cardPoly
#print Prony.synth
#print Prony.Gram
#print Prony.Box
#print Prony.low
#print Prony.high
#print Prony.Robust
#print Prony.contrast
#print Prony.Covers
#print Prony.Suffix.test
#print Prony.Suffix.tilt
#print Prony.Suffix.Signed
#print Prony.sample
#print Prony.tail
#print Prony.Hit
#print Prony.outside
#print Prony.kernel
#print Prony.budget
#print Prony.response
#print Prony.blend
#print Prony.scaled
#print Prony.Best
#print Prony.AtCorner
#print Prony.pivotVector
#print Prony.mixed
#print Prony.crossMass
#print Prony.velocity
#print Prony.conditionNumber
#print Prony.Example.nodes
#print Prony.Example.data

#check Prony.pencil_expansion
#check Prony.quadrature
#check Prony.rule_pd
#check Prony.pd_envelope
#check Prony.robust_test
#check Prony.two_corners
#check Prony.node_le
#check Prony.node_lt
#check Prony.node_gap
#check Prony.Suffix.cut
#check Prony.Suffix.sandwich
#check Prony.rule_unique
#check Prony.continuous_rule
#check Prony.interleaved
#check Prony.projection
#check Prony.node_interval
#check Prony.tail_interval
#check Prony.support_test
#check Prony.exact_radius
#check Prony.secular
#check Prony.target_test
#check Prony.nearest
#check Prony.open_box
#check Prony.best_iff_corner
#check Prony.attainment
#check Prony.resp_strict
#check Prony.crossing
#check Prony.reachable
#check Prony.gap_classification
#check Prony.node_displacement
#check Prony.node_derivative
#check Prony.condition_bound
#check Prony.condition_sharp
#check Prony.direction_path
#check Prony.Example.radius
#check Prony.Example.beyond_radius
#check Prony.Example.cancellation
#check Prony.Example.window
#check Prony.best_unique
#check Prony.best_observations

#print axioms Prony.pencil_expansion
#print axioms Prony.moment_symmetric
#print axioms Prony.form_matrix
#print axioms Prony.form_lower
#print axioms Prony.form_upper
#print axioms Prony.moment_posDef
#print axioms Prony.geometric_dual
#print axioms Prony.geometric_simple
#print axioms Prony.expansion_moments
#print axioms Prony.quadrature
#print axioms Prony.cardPoly_degree
#print axioms Prony.plus_coeff_nonneg
#print axioms Prony.cardPoly_ne
#print axioms Prony.value_synth
#print axioms Prony.value_pivot
#print axioms Prony.synth_injective
#print axioms Prony.synth_surjective
#print axioms Prony.synth_majorant
#print axioms Prony.gram_eval
#print axioms Prony.gram_pd
#print axioms Prony.gram_reflect
#print axioms Prony.form_sub
#print axioms Prony.pd_envelope
#print axioms Prony.lower_gram_exact
#print axioms Prony.upper_gram_exact
#print axioms Prony.lower_gram
#print axioms Prony.upper_gram
#print axioms Prony.rule_pd
#print axioms Prony.signed_sq
#print axioms Prony.corner_mem
#print axioms Prony.box_alt
#print axioms Prony.local_error
#print axioms Prony.low_error
#print axioms Prony.high_error
#print axioms Prony.robust_test
#print axioms Prony.segment_mem
#print axioms Prony.two_corners
#print axioms Prony.covers_step
#print axioms Prony.contrast_step
#print axioms Prony.covers_unit
#print axioms Prony.covers_prod
#print axioms Prony.covers_squares
#print axioms Prony.reversed_pivot
#print axioms Prony.node_le
#print axioms Prony.node_lt
#print axioms Prony.nodal_sign
#print axioms Prony.pair_nonneg
#print axioms Prony.gap_witness
#print axioms Prony.node_gap
#print axioms Prony.Suffix.test_tilt
#print axioms Prony.Suffix.delete_zero
#print axioms Prony.Suffix.delete_signed
#print axioms Prony.Suffix.neville
#print axioms Prony.Suffix.cut
#print axioms Prony.Suffix.signed_pair
#print axioms Prony.Suffix.split_open
#print axioms Prony.Suffix.split_closed
#print axioms Prony.Suffix.sandwich
#print axioms Prony.sample_surjective
#print axioms Prony.gram_delta
#print axioms Prony.gram_rigidity
#print axioms Prony.masses_unique
#print axioms Prony.rule_of_weak
#print axioms Prony.mass_bound
#print axioms Prony.continuous_rule
#print axioms Prony.statistic_range
#print axioms Prony.det_gram
#print axioms Prony.rule_gram
#print axioms Prony.det_rule_pos
#print axioms Prony.det_lower
#print axioms Prony.det_lower_zero
#print axioms Prony.det_pair
#print axioms Prony.off_range_pos
#print axioms Prony.detect
#print axioms Prony.detect_open
#print axioms Prony.rule_unique
#print axioms Prony.interleaved
#print axioms Prony.separated
#print axioms Prony.tail_antitone
#print axioms Prony.projection
#print axioms Prony.node_interval
#print axioms Prony.tail_interval
#print axioms Prony.support_test
#print axioms Prony.interpolate_value
#print axioms Prony.kernel_square
#print axioms Prony.kernel_attained
#print axioms Prony.rank_test
#print axioms Prony.low_rank
#print axioms Prony.high_rank
#print axioms Prony.exact_radius
#print axioms Prony.outside_monomial
#print axioms Prony.rank_one_det
#print axioms Prony.secular
#print axioms Prony.shared_rigidity
#print axioms Prony.secular_pair
#print axioms Prony.target_test
#print axioms Prony.budget_mono
#print axioms Prony.signed_mem
#print axioms Prony.nearest
#print axioms Prony.pd_segment
#print axioms Prony.local_bracket
#print axioms Prony.open_box
#print axioms Prony.contract
#print axioms Prony.blend_alt
#print axioms Prony.small_blend
#print axioms Prony.blend_diff
#print axioms Prony.improve
#print axioms Prony.corner_rigid
#print axioms Prony.corner_distance
#print axioms Prony.best_iff_corner
#print axioms Prony.response_endpoints
#print axioms Prony.signed_rule
#print axioms Prony.scalar_window
#print axioms Prony.signed_target
#print axioms Prony.attainment
#print axioms Prony.outside_ne
#print axioms Prony.resp_term
#print axioms Prony.gap_ne
#print axioms Prony.resp_strict
#print axioms Prony.cancel_gap
#print axioms Prony.gap_ivt
#print axioms Prony.crossing
#print axioms Prony.reachable
#print axioms Prony.no_best_iff
#print axioms Prony.gap_classification
#print axioms Prony.pivot_eval
#print axioms Prony.pivot_zero
#print axioms Prony.mixed_eval
#print axioms Prony.node_displacement
#print axioms Prony.crossMass_pos
#print axioms Prony.continuous_card_coeff
#print axioms Prony.continuous_pivot
#print axioms Prony.unique_nodes
#print axioms Prony.continuous_crossMass
#print axioms Prony.secant_test
#print axioms Prony.tendsto_secant_test
#print axioms Prony.node_derivative
#print axioms Prony.pivot_sign
#print axioms Prony.pivot_bound
#print axioms Prony.condition_bound
#print axioms Prony.geometric_velocity
#print axioms Prony.condition_sharp
#print axioms Prony.direction_path
#print axioms Prony.Example.rule
#print axioms Prony.Example.cardinals
#print axioms Prony.Example.formula
#print axioms Prony.Example.radius
#print axioms Prony.Example.beyond_radius
#print axioms Prony.Example.cancellation
#print axioms Prony.Example.window
#print axioms Prony.best_unique
#print axioms Prony.best_observations
