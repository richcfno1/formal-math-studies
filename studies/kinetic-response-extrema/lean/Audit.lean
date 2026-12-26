import Main

/-! Definitions, statements, and complete dependency reports. -/

-- Channels
#print Kinetic.Setup
#print Kinetic.Channel
#print Kinetic.Positive
#print Kinetic.prob
#print Kinetic.low
#print Kinetic.high
#print Kinetic.mid
#print Kinetic.drive
#print Kinetic.inward
#print Kinetic.outward
#print Kinetic.Balanced
#print Kinetic.Fits
#print Kinetic.branch
#print Kinetic.build
#print Kinetic.left
#print Kinetic.right
#check Kinetic.lo_pos
#check Kinetic.hi_pos
#check Kinetic.mid_pos
#check Kinetic.drive_eq
#check Kinetic.recover_left
#check Kinetic.recover_right
#check Kinetic.branch_current
#check Kinetic.build_current
#check Kinetic.solve_channel
#check Kinetic.build_positive
#check Kinetic.total_current
#check Kinetic.build_fits
#check Kinetic.rebuild
#check Kinetic.allocation_sums
#check Kinetic.allocated
#check Kinetic.two_tests
#check Kinetic.parametrization
#check Kinetic.build_injective

-- Stationary
#print Kinetic.Levels
#print Kinetic.ScaleBy
#print Kinetic.profile
#print Kinetic.baseline
#print Kinetic.mass
#print Kinetic.normZ
#print Kinetic.density
#print Kinetic.Conserved
#check Kinetic.mass_scale
#check Kinetic.norm_pos
#check Kinetic.mass_one
#check Kinetic.conserved_scale
#check Kinetic.fit_stationary
#check Kinetic.test_from_density
#check Kinetic.elimination
#check Kinetic.stationary_unique

-- BinaryShift
#print Kinetic.binaryShift
#check Kinetic.binaryShift_pos
#check Kinetic.binaryShift_anti
#check Kinetic.binaryShift_continuous
#check Kinetic.binaryShift_pair

-- Binary
#print Kinetic.binary
#check Kinetic.binaryShift_log
#check Kinetic.binary_realization

-- Divergence
#print Kinetic.cell
#print Kinetic.kl
#check Kinetic.cell_nonneg
#check Kinetic.cell_zero
#check Kinetic.kl_cells
#check Kinetic.kl_nonneg
#check Kinetic.kl_zero
#check Kinetic.kl_self
#check Kinetic.kl_range_forward
#print Kinetic.pair
#check Kinetic.pair_prob
#check Kinetic.pair_kl
#check Kinetic.kl_range

-- Production
#print Kinetic.ep
#print Kinetic.channelCost
#print Kinetic.cost
#print Kinetic.production
#print Kinetic.floorCost
#print Kinetic.curve
#check Kinetic.ep_scale
#check Kinetic.log_path
#check Kinetic.affinity
#check Kinetic.channel_account
#check Kinetic.drive_account
#check Kinetic.production_identity
#check Kinetic.cost_formula
#check Kinetic.curve_floor
#check Kinetic.sharp_floor

-- Realization
#print Kinetic.spread
#check Kinetic.count_aux
#check Kinetic.spread_prob
#check Kinetic.spread_kl
#check Kinetic.realize_kl
#print Kinetic.excessLine
#print Kinetic.feasible
#check Kinetic.curve_line
#check Kinetic.line_region
#check Kinetic.cost_necessary
#check Kinetic.cost_sufficient
#check Kinetic.full_range

-- Bounded
#print Kinetic.Ceiling
#print Kinetic.Limited
#print Kinetic.chord
#check Kinetic.chord_gap
#check Kinetic.chord_bound
#check Kinetic.sum_chord
#check Kinetic.kl_ceiling
#print Kinetic.topCost
#print Kinetic.Contrast
#check Kinetic.contrast_iff
#check Kinetic.production_upper
#check Kinetic.extremizers

-- Stability
#print Kinetic.hell
#check Kinetic.root_remainder
#check Kinetic.hell_le
#check Kinetic.hell_comm
#check Kinetic.reversible_stability
#check Kinetic.balanced_base
#check Kinetic.one_path

-- Main
#check Kinetic.capped_envelope
#check Kinetic.simultaneous_extrema
#check Kinetic.two_readings
#check Kinetic.observational_equivalence
#check Kinetic.all_drives
#print Kinetic.exampleNet
#print Kinetic.exampleMass
#check Kinetic.four_states

#print axioms Kinetic.lo_pos
#print axioms Kinetic.hi_pos
#print axioms Kinetic.mid_pos
#print axioms Kinetic.drive_eq
#print axioms Kinetic.recover_left
#print axioms Kinetic.recover_right
#print axioms Kinetic.branch_current
#print axioms Kinetic.build_current
#print axioms Kinetic.solve_channel
#print axioms Kinetic.build_positive
#print axioms Kinetic.total_current
#print axioms Kinetic.build_fits
#print axioms Kinetic.rebuild
#print axioms Kinetic.allocation_sums
#print axioms Kinetic.allocated
#print axioms Kinetic.two_tests
#print axioms Kinetic.parametrization
#print axioms Kinetic.build_injective
#print axioms Kinetic.mass_scale
#print axioms Kinetic.norm_pos
#print axioms Kinetic.mass_one
#print axioms Kinetic.conserved_scale
#print axioms Kinetic.fit_stationary
#print axioms Kinetic.test_from_density
#print axioms Kinetic.elimination
#print axioms Kinetic.stationary_unique
#print axioms Kinetic.binaryShift_pos
#print axioms Kinetic.binaryShift_anti
#print axioms Kinetic.binaryShift_continuous
#print axioms Kinetic.binaryShift_pair
#print axioms Kinetic.binaryShift_log
#print axioms Kinetic.binary_realization
#print axioms Kinetic.cell_nonneg
#print axioms Kinetic.cell_zero
#print axioms Kinetic.kl_cells
#print axioms Kinetic.kl_nonneg
#print axioms Kinetic.kl_zero
#print axioms Kinetic.kl_self
#print axioms Kinetic.kl_range_forward
#print axioms Kinetic.pair_prob
#print axioms Kinetic.pair_kl
#print axioms Kinetic.kl_range
#print axioms Kinetic.ep_scale
#print axioms Kinetic.log_path
#print axioms Kinetic.affinity
#print axioms Kinetic.channel_account
#print axioms Kinetic.drive_account
#print axioms Kinetic.production_identity
#print axioms Kinetic.cost_formula
#print axioms Kinetic.curve_floor
#print axioms Kinetic.sharp_floor
#print axioms Kinetic.count_aux
#print axioms Kinetic.spread_prob
#print axioms Kinetic.spread_kl
#print axioms Kinetic.realize_kl
#print axioms Kinetic.curve_line
#print axioms Kinetic.line_region
#print axioms Kinetic.cost_necessary
#print axioms Kinetic.cost_sufficient
#print axioms Kinetic.full_range
#print axioms Kinetic.chord_gap
#print axioms Kinetic.chord_bound
#print axioms Kinetic.sum_chord
#print axioms Kinetic.kl_ceiling
#print axioms Kinetic.contrast_iff
#print axioms Kinetic.production_upper
#print axioms Kinetic.extremizers
#print axioms Kinetic.root_remainder
#print axioms Kinetic.hell_le
#print axioms Kinetic.hell_comm
#print axioms Kinetic.reversible_stability
#print axioms Kinetic.balanced_base
#print axioms Kinetic.one_path
#print axioms Kinetic.capped_envelope
#print axioms Kinetic.simultaneous_extrema
#print axioms Kinetic.two_readings
#print axioms Kinetic.observational_equivalence
#print axioms Kinetic.all_drives
#print axioms Kinetic.four_states
