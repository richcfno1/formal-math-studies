import Main

/-! Definitions, main statements and axiom dependencies of every named proof. -/

#print Season.Timing
#print Season.lag
#print Season.ShiftMean
#print Season.mixture
#print Season.Evenly
#print Season.mechanical
#print Season.Rate
#print Season.Level
#print Season.history
#print Season.pulse
#print Season.Orbit
#print Season.step
#print Season.capacity
#print Season.stock
#print Season.curve
#print Season.corrected
#print Season.slope
#print Season.excess
#print Season.visits
#print Season.window
#print Season.uneven
#print Season.affine
#print Season.Smoother
#print Season.Rotation
#print Season.spread
#print Season.gain
#print Season.gradient
#print Season.factor
#print Season.income
#print Season.census
#print Season.moment
#print Season.reciprocal
#print Season.reward
#print Season.mean
#print Season.adjusted
#print Season.discrepancy
#print Season.spike
#print Season.constant
#print Season.tail
#print Season.budget
#print Season.leg
#print Season.journey
#print Season.cycle
#print Season.resolution

#check Season.pulse_orbit
#check Season.unique_orbit
#check Season.low_update
#check Season.high_update
#check Season.cycle_iterations
#check Season.attractor
#check Season.all_capacities
#check Season.mechanical_timing
#check Season.mechanical_even
#check Season.balanced_iff
#check Season.linear_law
#check Season.reciprocal_one
#check Season.reciprocal_two
#check Season.moment_law
#check Season.even_stability
#check Season.reciprocal_min_stability
#check Season.reciprocal_minimum
#check Season.smoothing_stability
#check Season.mean_comparison
#check Season.mean_stability
#check Season.mean_rigid
#check Season.spike_comparison
#check Season.constant_comparison
#check Season.mean_expansion
#check Season.mean_limit
#check Season.comparison_sharp
#check Season.separation
#check Season.mean_min_stability
#check Season.mean_minimum
#check Season.weak_regime
#check Season.strict_pair

#print axioms Season.rotate_sum
#print axioms Season.sum_mod
#print axioms Season.timed_pos
#print axioms Season.length_pos
#print axioms Season.lag_zero
#print axioms Season.lag_one
#print axioms Season.lag_succ
#print axioms Season.lag_period
#print axioms Season.lag_total
#print axioms Season.lag_bound
#print axioms Season.lag_positive
#print axioms Season.lag_cast
#print axioms Season.lag_mix
#print axioms Season.mixture_total
#print axioms Season.mixture_of_constant
#print axioms Season.floor_split
#print axioms Season.mechanical_cast
#print axioms Season.lag_mechanical
#print axioms Season.floor_window
#print axioms Season.mechanical_even
#print axioms Season.mechanical_timing
#print axioms Season.ceiling_pos
#print axioms Season.base_pos
#print axioms Season.denominator
#print axioms Season.history_step
#print axioms Season.pulse_formula
#print axioms Season.history_wrap
#print axioms Season.pulse_orbit
#print axioms Season.orbit_iter
#print axioms Season.unique_orbit
#print axioms Season.pulse_positive
#print axioms Season.pulse_bounds
#print axioms Season.input_bounds
#print axioms Season.stock_pos
#print axioms Season.capacity_pos
#print axioms Season.to_step
#print axioms Season.low_update
#print axioms Season.high_update
#print axioms Season.curve_pos
#print axioms Season.next_slope
#print axioms Season.slopes
#print axioms Season.tangent
#print axioms Season.excess_nonneg
#print axioms Season.excess_zero
#print axioms Season.power_support
#print axioms Season.mix_support
#print axioms Season.mix_bound
#print axioms Season.visit_formula
#print axioms Season.uneven_nonneg
#print axioms Season.uneven_zero
#print axioms Season.affine_sum
#print axioms Season.floor_bound
#print axioms Season.balanced_window
#print axioms Season.window_lower
#print axioms Season.even_stability
#print axioms Season.even_bound
#print axioms Season.even_iff
#print axioms Season.shift_gap
#print axioms Season.smooth_spread
#print axioms Season.rigid_shift
#print axioms Season.smooth_lag
#print axioms Season.smooth_pulse
#print axioms Season.window_upper
#print axioms Season.first_window
#print axioms Season.smoothing_stability
#print axioms Season.reciprocal_identity
#print axioms Season.below
#print axioms Season.stock_difference
#print axioms Season.increasing_stock
#print axioms Season.gain_tangent
#print axioms Season.gradient_lower
#print axioms Season.pulse_input
#print axioms Season.energy_support
#print axioms Season.income_bound
#print axioms Season.census_const
#print axioms Season.census_add
#print axioms Season.census_sub
#print axioms Season.census_mul
#print axioms Season.census_step
#print axioms Season.linear_law
#print axioms Season.moment_law
#print axioms Season.reciprocal_one
#print axioms Season.reciprocal_two
#print axioms Season.reward_step
#print axioms Season.total_mean
#print axioms Season.reward_limit
#print axioms Season.adjusted_limit
#print axioms Season.moment_delta
#print axioms Season.adjusted_step
#print axioms Season.adjusted_order
#print axioms Season.mean_comparison
#print axioms Season.moment_stability
#print axioms Season.mean_stability
#print axioms Season.rotation_symm
#print axioms Season.rotation_smooth
#print axioms Season.lag_join
#print axioms Season.discrepancy_period
#print axioms Season.max_discrepancy
#print axioms Season.balanced_phase
#print axioms Season.lag_last
#print axioms Season.balanced_rotation
#print axioms Season.rotation_even
#print axioms Season.balanced_iff
#print axioms Season.square_rate
#print axioms Season.moment_order
#print axioms Season.mean_order
#print axioms Season.moment_rigid
#print axioms Season.mean_rigid
#print axioms Season.reciprocal_delta
#print axioms Season.reciprocal_min_stability
#print axioms Season.reciprocal_minimum
#print axioms Season.spike_floor
#print axioms Season.spike_timing
#print axioms Season.constant_timing
#print axioms Season.mechanical_floor
#print axioms Season.constant_smoother
#print axioms Season.slack_total
#print axioms Season.spike_vector
#print axioms Season.spike_smoother
#print axioms Season.spike_comparison
#print axioms Season.constant_comparison
#print axioms Season.stock_series
#print axioms Season.tail_bound
#print axioms Season.tail_census
#print axioms Season.mean_series
#print axioms Season.mean_expansion
#print axioms Season.budget_limit
#print axioms Season.mean_limit
#print axioms Season.comparison_sharp
#print axioms Season.step_domain
#print axioms Season.damped
#print axioms Season.leg_formula
#print axioms Season.journey_formula
#print axioms Season.one_cycle
#print axioms Season.cycle_iterations
#print axioms Season.attractor
#print axioms Season.scale_step
#print axioms Season.all_capacities
#print axioms Season.defect_two
#print axioms Season.defect_floor
#print axioms Season.separation
#print axioms Season.mean_min_stability
#print axioms Season.mean_minimum
#print axioms Season.weak_regime
#print axioms Season.strict_pair
