import Main

-- Margins
#print Rent.Supports
#print axioms Rent.Supports
#print Rent.Inside
#print axioms Rent.Inside
#print Rent.Fair
#print axioms Rent.Fair
#print Rent.total
#print axioms Rent.total
#print Rent.Nearby
#print axioms Rent.Nearby
#print Rent.Robust
#print axioms Rent.Robust
#print Rent.margin
#print axioms Rent.margin
#check Rent.robust_iff
#print axioms Rent.robust_iff
#print axioms Rent.fair_iff
#print axioms Rent.total_mono
#print axioms Rent.total_strict

-- Closure
#print Rent.via
#print axioms Rent.via
#print Rent.sweep
#print axioms Rent.sweep
#print Rent.Closed
#print axioms Rent.Closed
#print axioms Rent.sweep_le
#print axioms Rent.sweep_iff
#print axioms Rent.sweep_triangle
#print Rent.close
#print axioms Rent.close
#print axioms Rent.close_iff
#print axioms Rent.close_le
#check Rent.close_valid
#print axioms Rent.close_valid
#print axioms Rent.close_nonneg
#print axioms Rent.column
#print axioms Rent.roundtrip
#print axioms Rent.intrinsic
#check Rent.feasible_iff
#print axioms Rent.feasible_iff

-- Box
#print Rent.liftFloor
#print axioms Rent.liftFloor
#print Rent.lowerCap
#print axioms Rent.lowerCap
#print axioms Rent.floor_le
#print axioms Rent.le_cap
#print axioms Rent.floor_ge
#print axioms Rent.cap_le
#print axioms Rent.floor_above
#print axioms Rent.cap_below
#print axioms Rent.floor_support
#print axioms Rent.cap_support
#print axioms Rent.least_above
#print axioms Rent.greatest_below
#print axioms Rent.box_iff
#print axioms Rent.endpoints

-- Moves
#print Rent.Tied
#print axioms Rent.Tied
#print axioms Rent.tied_fixed
#check Rent.tied_iff
#print axioms Rent.tied_iff
#print Rent.block
#print axioms Rent.block
#print Rent.follows
#print axioms Rent.follows
#print axioms Rent.mem_block
#print axioms Rent.mem_follows
#print axioms Rent.mem_self
#print axioms Rent.follows_self
#print axioms Rent.follows_sub
#print axioms Rent.forced_move
#print axioms Rent.minimal_move
#print Rent.raiseByOne
#print axioms Rent.raiseByOne
#print axioms Rent.raise_ge
#print axioms Rent.raise_total
#print axioms Rent.raise_support
#print axioms Rent.step

-- Gaps
#print Rent.GapsAtMost
#print axioms Rent.GapsAtMost
#print Rent.Bounded
#print axioms Rent.Bounded
#print axioms Rent.block_pos
#check Rent.bracket
#print axioms Rent.bracket
#print axioms Rent.bounded_gaps
#check Rent.isolate
#print axioms Rent.isolate
#check Rent.gaps_iff
#print axioms Rent.gaps_iff

-- Separation
#print Rent.Strict
#print axioms Rent.Strict
#print axioms Rent.via_strict
#print axioms Rent.sweep_strict
#print axioms Rent.singleton_iff
#print axioms Rent.strict_grid
#print axioms Rent.strict_bounded
#print axioms Rent.gaps_close
#check Rent.grid_iff
#print axioms Rent.grid_iff
#print axioms Rent.exact_target

-- Grid
#print Rent.scale
#print axioms Rent.scale
#print Rent.onGrid
#print axioms Rent.onGrid
#print Rent.down
#print axioms Rent.down
#print Rent.up
#print axioms Rent.up
#print axioms Rent.divide_edge
#print axioms Rent.down_support
#print axioms Rent.up_support
#print axioms Rent.down_le
#print axioms Rent.le_up
#print axioms Rent.down_up
#print axioms Rent.down_lower
#print axioms Rent.up_upper
#print axioms Rent.down_up_total
#print Rent.Fractional
#print axioms Rent.Fractional
#print axioms Rent.grid_bracket
#print axioms Rent.interpolate
#print axioms Rent.fractional_iff

-- Frontier
#print Rent.Integral
#print axioms Rent.Integral
#print Rent.Tolerance
#print axioms Rent.Tolerance
#print axioms Rent.emulation
#print axioms Rent.gaps_tolerance
#print axioms Rent.fractional_close
#print axioms Rent.tolerance_zero
#check Rent.tolerance_iff
#print axioms Rent.tolerance_iff
#check Rent.no_loss_iff
#print axioms Rent.no_loss_iff
#print axioms Rent.relax_one
#check Rent.robust_discount
#print axioms Rent.robust_discount

-- Probes
#print Rent.slack
#print axioms Rent.slack
#print axioms Rent.slack_closed
#print axioms Rent.slack_nn
#print axioms Rent.slack_iff
#print Rent.response
#print axioms Rent.response
#check Rent.response_spec
#print axioms Rent.response_spec
#print axioms Rent.equal_response
#print Rent.ask
#print axioms Rent.ask
#print Rent.paired
#print axioms Rent.paired
#print axioms Rent.single_formula
#check Rent.free_probe
#print axioms Rent.free_probe
#print axioms Rent.single_response

-- Identification
#print Rent.ProbesAgree
#print axioms Rent.ProbesAgree
#print axioms Rent.identify
#check Rent.recover
#print axioms Rent.recover
#print Rent.multiplicity
#print axioms Rent.multiplicity
#print axioms Rent.unary_histogram
#print axioms Rent.unary_zero
#print axioms Rent.unary_group
#check Rent.unary_iff
#print axioms Rent.unary_iff

-- Matching
#print axioms Rent.cycle_perm
#check Rent.alternative
#print axioms Rent.alternative
#print Rent.Unique
#print axioms Rent.Unique
#print axioms Rent.unique_iff
#print Rent.welfare
#print axioms Rent.welfare
#print axioms Rent.welfare_iff

-- Spectra
#print Rent.Event
#print axioms Rent.Event
#print Rent.forces
#print axioms Rent.forces
#print Rent.bit
#print axioms Rent.bit
#print Rent.Binary
#print axioms Rent.Binary
#print axioms Rent.forces_refl
#print axioms Rent.forces_trans
#print axioms Rent.encode
#print axioms Rent.prefix_value
#print axioms Rent.decode
#print axioms Rent.event_total
#check Rent.spectrum
#print axioms Rent.spectrum

-- Replication
#print Rent.Copies
#print axioms Rent.Copies
#print Rent.reports
#print axioms Rent.reports
#print axioms Rent.copy_rule
#print axioms Rent.copy_total
#check Rent.realization
#print axioms Rent.realization

-- Extremes
#print Rent.around
#print axioms Rent.around
#print Rent.reverseArc
#print axioms Rent.reverseArc
#print axioms Rent.around_closed
#print axioms Rent.reverse_closed
#check Rent.one_blind
#print axioms Rent.one_blind
#check Rent.two_see
#print axioms Rent.two_see
#print Rent.flat
#print axioms Rent.flat
#print axioms Rent.flat_margin
#check Rent.discount_sharp
#print axioms Rent.discount_sharp

-- Assignments
#print Rent.Assigned
#print axioms Rent.Assigned
#print Rent.Protected
#print axioms Rent.Protected
#print axioms Rent.optimum
#print axioms Rent.transfer
#print axioms Rent.nearby_self
#check Rent.fixed_assignment
#print axioms Rent.fixed_assignment
#print Rent.moves
#print axioms Rent.moves
#print axioms Rent.sum_margin

-- Main
#check Rent.rational_test
#print axioms Rent.rational_test
#check Rent.integer_test
#print axioms Rent.integer_test
#check Rent.worst_gap
#print axioms Rent.worst_gap
#check Rent.reserve_criterion
#print axioms Rent.reserve_criterion
#check Rent.sole_optimum
#print axioms Rent.sole_optimum
