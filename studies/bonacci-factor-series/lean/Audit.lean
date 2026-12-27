import Main

/-! Core definitions, headline statements and dependencies of all proofs. -/

#print Bonacci.Word
#print Bonacci.lift
#print Bonacci.image
#print Bonacci.expand
#print Bonacci.row
#print Bonacci.word
#print Bonacci.occ
#print Bonacci.Series
#print Bonacci.plus
#print Bonacci.scale
#print Bonacci.tail
#print Bonacci.conv
#print Bonacci.unit
#print Bonacci.power
#print Bonacci.delay
#print Bonacci.Bound
#print Bonacci.Poly
#print Bonacci.Degree
#print Bonacci.D
#print Bonacci.quotient
#print Bonacci.Above
#print Bonacci.Exact
#print Bonacci.Top
#print Bonacci.counts
#print Bonacci.Appears
#print Bonacci.ending
#print Bonacci.defect
#print Bonacci.gap
#print Bonacci.Separated
#print Bonacci.raised
#print Bonacci.tower
#print Bonacci.Low
#print Bonacci.seeds
#print Bonacci.previous
#print Bonacci.numerator
#print Bonacci.floorLetter
#print Bonacci.ceilingLetter
#print Bonacci.height
#print Bonacci.base
#print Bonacci.test
#print Bonacci.exponent
#print Bonacci.choose
#print Bonacci.partialSum
#print Bonacci.moment
#print Bonacci.source
#print Bonacci.pascal
#print Bonacci.First
#print Bonacci.Crosses
#print Bonacci.joinCount
#print Bonacci.allowance
#print Bonacci.witness
#print Bonacci.recognize
#print Bonacci.Shortest

#check Bonacci.sample_word
#check Bonacci.recognize_correct
#check Bonacci.first_window
#check Bonacci.bivariate
#check Bonacci.tower_formula
#check Bonacci.rationality
#check Bonacci.classification
#check Bonacci.denominator
#check Bonacci.optimal_order
#check Bonacci.exceptional
#check Bonacci.uniform_bound
#check Bonacci.transient_iff
#check Bonacci.reduced_formula
#check Bonacci.reduced_transient_iff
#check Bonacci.singles
#check Bonacci.doubles
#check Bonacci.eventual_sign
#check Bonacci.positive_detects
#check Bonacci.top_exact
#check Bonacci.moment_zero
#check Bonacci.moment_step
#check Bonacci.moment_orders
#check Bonacci.sample_exception
#check Bonacci.sample_full
#check Bonacci.sharp_all_lengths
#check Bonacci.bounded_top

-- Iterates
#print axioms Bonacci.lift_zero
#print axioms Bonacci.lift_add
#print axioms Bonacci.lift_mem
#print axioms Bonacci.lift_ne
#print axioms Bonacci.expand_append
#print axioms Bonacci.image_lift
#print axioms Bonacci.expand_lift
#print axioms Bonacci.row_step
#print axioms Bonacci.row_final
#print axioms Bonacci.word_step
#print axioms Bonacci.word_head
#print axioms Bonacci.row_head
#print axioms Bonacci.expand_last
#print axioms Bonacci.word_last
#print axioms Bonacci.expand_max
#print axioms Bonacci.word_max

-- Occurrences
#print axioms Bonacci.occ_nonneg
#print axioms Bonacci.occ_pos
#print axioms Bonacci.occ_exclude
#print axioms Bonacci.occ_append
#print axioms Bonacci.blocked_start
#print axioms Bonacci.occ_blocked
#print axioms Bonacci.occ_lift
#print axioms Bonacci.occ_small

-- Series
#print axioms Bonacci.conv_zero
#print axioms Bonacci.conv_left
#print axioms Bonacci.conv_right
#print axioms Bonacci.conv_comm
#print axioms Bonacci.conv_plus
#print axioms Bonacci.conv_scale
#print axioms Bonacci.conv_tail
#print axioms Bonacci.conv_assoc
#print axioms Bonacci.conv_swap
#print axioms Bonacci.conv_unit
#print axioms Bonacci.power_succ
#print axioms Bonacci.delay_zero
#print axioms Bonacci.delay_add
#print axioms Bonacci.delay_at
#print axioms Bonacci.delay_plus
#print axioms Bonacci.conv_delay
#print axioms Bonacci.delay_conv
#print axioms Bonacci.bound_delay
#print axioms Bonacci.bound_plus
#print axioms Bonacci.bound_conv
#print axioms Bonacci.edge_conv
#print axioms Bonacci.degree_conv
#print axioms Bonacci.poly_conv
#print axioms Bonacci.poly_plus
#print axioms Bonacci.poly_delay
#print axioms Bonacci.poly_strip

-- Denominator
#print axioms Bonacci.D_zero
#print axioms Bonacci.D_one
#print axioms Bonacci.D_degree
#print axioms Bonacci.power_degree
#print axioms Bonacci.D_poly
#print axioms Bonacci.D_tail
#print axioms Bonacci.D_next
#print axioms Bonacci.D_step
#print axioms Bonacci.D_diff
#print axioms Bonacci.D_div
#print axioms Bonacci.D_unique
#print axioms Bonacci.D_clear
#print axioms Bonacci.D_initial
#print axioms Bonacci.D_initial_rev

-- Signs
#print axioms Bonacci.record_high
#print axioms Bonacci.prefix_bound
#print axioms Bonacci.sign_dichotomy
#print axioms Bonacci.eventual_sign
#print axioms Bonacci.conv_nonneg_at
#print axioms Bonacci.conv_vanish_at
#print axioms Bonacci.strip_positive
#print axioms Bonacci.positive_detects

-- Minimal
#print axioms Bonacci.poly_power
#print axioms Bonacci.top_poly
#print axioms Bonacci.top_step
#print axioms Bonacci.top_base
#print axioms Bonacci.top_divides
#print axioms Bonacci.top_exact
#print axioms Bonacci.degree_exists
#print axioms Bonacci.degree_unique
#print axioms Bonacci.order_bound

-- Boundary
#print axioms Bonacci.occurs_iff
#print axioms Bonacci.counts_mono
#print axioms Bonacci.gap_root
#print axioms Bonacci.gap_start
#print axioms Bonacci.gap_last
#print axioms Bonacci.gap_step
#print axioms Bonacci.gap_nonneg
#print axioms Bonacci.defect_nonneg
#print axioms Bonacci.gap_zero
#print axioms Bonacci.defect_zero
#print axioms Bonacci.defect_bound
#print axioms Bonacci.defect_high
#print axioms Bonacci.defect_poly
#print axioms Bonacci.count_low
#print axioms Bonacci.count_lift
#print axioms Bonacci.count_lift_high

-- Tower
#print axioms Bonacci.low_ne
#print axioms Bonacci.raised_zero
#print axioms Bonacci.raised_succ
#print axioms Bonacci.raised_ne
#print axioms Bonacci.tower_zero
#print axioms Bonacci.tower_one
#print axioms Bonacci.tower_step
#print axioms Bonacci.bivariate
#print axioms Bonacci.tower_formula
#print axioms Bonacci.numerator_bound
#print axioms Bonacci.zero_down
#print axioms Bonacci.appears_up
#print axioms Bonacci.appears_level
#print axioms Bonacci.tower_full
#print axioms Bonacci.tower_reduced

-- Language
#print axioms Bonacci.floor_spec
#print axioms Bonacci.ceiling_spec
#print axioms Bonacci.normal_form
#print axioms Bonacci.tower_window
#print axioms Bonacci.first_window
#print axioms Bonacci.test_correct
#print axioms Bonacci.classification
#print axioms Bonacci.exceptional

-- Moments
#print axioms Bonacci.vanish_level
#print axioms Bonacci.finite_sum
#print axioms Bonacci.conv_prefix
#print axioms Bonacci.conv_sum
#print axioms Bonacci.partial_identity
#print axioms Bonacci.moment_equation
#print axioms Bonacci.moment_zero
#print axioms Bonacci.moment_step
#print axioms Bonacci.sum_develops
#print axioms Bonacci.term_le
#print axioms Bonacci.source_poly
#print axioms Bonacci.moment_top

-- Sharp
#print axioms Bonacci.first_iff
#print axioms Bonacci.first_lift
#print axioms Bonacci.zero_pair
#print axioms Bonacci.pair_block
#print axioms Bonacci.pair_first
#print axioms Bonacci.doubles
#print axioms Bonacci.singles

-- Criterion
#print axioms Bonacci.crossing_iff
#print axioms Bonacci.last_only
#print axioms Bonacci.last_defect
#print axioms Bonacci.numerator_last
#print axioms Bonacci.transient_iff
#print axioms Bonacci.reduced_formula
#print axioms Bonacci.reduced_transient_iff

-- Transient
#print axioms Bonacci.uniform_bound
#print axioms Bonacci.bounded_top

-- LongFactors
#print axioms Bonacci.word_prefix
#print axioms Bonacci.word_length
#print axioms Bonacci.tail_factor
#print axioms Bonacci.tail_cross
#print axioms Bonacci.sharp_all_lengths

-- Main
#print axioms Bonacci.recognize_correct
#print axioms Bonacci.rationality
#print axioms Bonacci.denominator
#print axioms Bonacci.top_shortest
#print axioms Bonacci.optimal_order
#print axioms Bonacci.moment_orders
#print axioms Bonacci.sample_word
#print axioms Bonacci.sample_exception
#print axioms Bonacci.sample_full
