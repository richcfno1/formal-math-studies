import Main

/-! Print definitions, statements and the dependencies of every declaration. -/

#print Monge.Axis
#print Monge.Grid
#print Monge.Cut
#print Monge.front
#print Monge.rows
#print Monge.cols
#print Monge.cdf
#print Monge.Plan
#print Monge.Balanced
#print Monge.Quota
#print Monge.upper
#print Monge.north
#print Monge.fill
#print Monge.bend
#print Monge.IsMonge
#print Monge.SameCost
#print Monge.box
#print Monge.encode
#print Monge.cost
#print Monge.rect
#print Monge.levels
#print Monge.skew
#print Monge.fee
#print Monge.penalty
#print Monge.Optimal
#print Monge.pin
#print Monge.Admissible
#print Monge.ramp
#print Monge.ray
#print Monge.signal
#print Monge.factor
#print Monge.checker
#print Monge.Separated
#print Monge.demoA
#print Monge.demoB
#print Monge.demoCost
#print Monge.target
#print Monge.entry
#print Monge.forward
#print Monge.step
#print Monge.orderKey
#print Monge.arc
#print Monge.weight
#print Monge.energy
#print Monge.before
#print Monge.flank
#print Monge.samples
#print Monge.sampleMap
#print Monge.quotaMap
#print Monge.Transcript
#print Monge.Observed

#check Monge.front_zero
#check Monge.front_full
#check Monge.front_sub
#check Monge.front_step
#check Monge.front_ext
#check Monge.front_diff
#check Monge.front_le
#check Monge.front_gap
#check Monge.cdf_add
#check Monge.cdf_sub
#check Monge.cdf_rows
#check Monge.cdf_cols
#check Monge.cdf_le
#check Monge.front_nonneg
#check Monge.north_nonneg
#check Monge.cdf_north
#check Monge.north_plan
#check Monge.residual_balance
#check Monge.fill_plan
#check Monge.residual_plan
#check Monge.fill_dominates
#check Monge.zero_bend_additive
#check Monge.sameCost_iff
#check Monge.bend_box
#check Monge.bend_sum
#check Monge.bend_encode
#check Monge.gauge_cost
#check Monge.cost_box
#check Monge.cost_encode
#check Monge.cost_gap
#check Monge.monge_iff_global
#check Monge.north_optimal
#check Monge.optimal_iff
#check Monge.fee_eq
#check Monge.fee_nonneg
#check Monge.fill_loss
#check Monge.fill_min
#check Monge.penalty_exact
#check Monge.free_quotas
#check Monge.rows_pin
#check Monge.cols_pin
#check Monge.pin_quota
#check Monge.pin_le
#check Monge.front_atom
#check Monge.rect_pin
#check Monge.min_ramp
#check Monge.fee_pin
#check Monge.signal_exact
#check Monge.ramp_pair
#check Monge.factor_bounds
#check Monge.bend_ray
#check Monge.diagonalizes
#check Monge.recover
#check Monge.bend_noise
#check Monge.noisy_recovery
#check Monge.noise_sharp
#check Monge.separation_exists
#check Monge.cost_ray
#check Monge.ray_identity
#check Monge.signal_cost
#check Monge.signal_bounds
#check Monge.signal_nonneg
#check Monge.face_iff
#check Monge.active_atom
#check Monge.face_order
#check Monge.demo_balanced
#check Monge.demo_large
#check Monge.demo_optimal
#check Monge.large_pin_misses
#check Monge.gap_one
#check Monge.gap_two
#check Monge.forward_gap
#check Monge.ramp_zero
#check Monge.ramp_positive
#check Monge.entry_diag
#check Monge.entry_cases
#check Monge.weight_pos
#check Monge.weight_nonneg
#check Monge.far_decreases
#check Monge.near_structure
#check Monge.arc_order
#check Monge.arc_unique
#check Monge.half_weight
#check Monge.split_row
#check Monge.isolate_flank
#check Monge.samples_eq
#check Monge.no_peak
#check Monge.near_zero
#check Monge.samples_kernel
#check Monge.samples_injective
#check Monge.compressed_inverse
#check Monge.signed_solution
#check Monge.nonzero_kernel
#check Monge.perturb
#check Monge.transcript_iff
#check Monge.query_lower
#check Monge.observed_iff
#check Monge.inverse_iff
#check Monge.target_injective
#check Monge.consistency
#check Monge.design_size

#print axioms Monge.Axis
#print axioms Monge.Grid
#print axioms Monge.Cut
#print axioms Monge.front
#print axioms Monge.front_zero
#print axioms Monge.front_full
#print axioms Monge.front_sub
#print axioms Monge.front_step
#print axioms Monge.front_ext
#print axioms Monge.front_diff
#print axioms Monge.front_le
#print axioms Monge.front_gap
#print axioms Monge.rows
#print axioms Monge.cols
#print axioms Monge.cdf
#print axioms Monge.Plan
#print axioms Monge.cdf_add
#print axioms Monge.cdf_sub
#print axioms Monge.cdf_rows
#print axioms Monge.cdf_cols
#print axioms Monge.cdf_le
#print axioms Monge.Balanced
#print axioms Monge.Quota
#print axioms Monge.upper
#print axioms Monge.north
#print axioms Monge.front_nonneg
#print axioms Monge.north_nonneg
#print axioms Monge.cdf_north
#print axioms Monge.north_plan
#print axioms Monge.fill
#print axioms Monge.residual_balance
#print axioms Monge.fill_plan
#print axioms Monge.residual_plan
#print axioms Monge.fill_dominates
#print axioms Monge.bend
#print axioms Monge.IsMonge
#print axioms Monge.SameCost
#print axioms Monge.zero_bend_additive
#print axioms Monge.sameCost_iff
#print axioms Monge.box
#print axioms Monge.bend_box
#print axioms Monge.encode
#print axioms Monge.bend_sum
#print axioms Monge.bend_encode
#print axioms Monge.cost
#print axioms Monge.gauge_cost
#print axioms Monge.rect
#print axioms Monge.cost_box
#print axioms Monge.cost_encode
#print axioms Monge.cost_gap
#print axioms Monge.monge_iff_global
#print axioms Monge.levels
#print axioms Monge.skew
#print axioms Monge.fee
#print axioms Monge.penalty
#print axioms Monge.Optimal
#print axioms Monge.north_optimal
#print axioms Monge.optimal_iff
#print axioms Monge.fee_eq
#print axioms Monge.fee_nonneg
#print axioms Monge.fill_loss
#print axioms Monge.fill_min
#print axioms Monge.penalty_exact
#print axioms Monge.free_quotas
#print axioms Monge.pin
#print axioms Monge.Admissible
#print axioms Monge.rows_pin
#print axioms Monge.cols_pin
#print axioms Monge.pin_quota
#print axioms Monge.pin_le
#print axioms Monge.front_atom
#print axioms Monge.rect_pin
#print axioms Monge.ramp
#print axioms Monge.min_ramp
#print axioms Monge.ray
#print axioms Monge.fee_pin
#print axioms Monge.signal
#print axioms Monge.signal_exact
#print axioms Monge.factor
#print axioms Monge.ramp_pair
#print axioms Monge.factor_bounds
#print axioms Monge.bend_ray
#print axioms Monge.diagonalizes
#print axioms Monge.recover
#print axioms Monge.bend_noise
#print axioms Monge.noisy_recovery
#print axioms Monge.checker
#print axioms Monge.noise_sharp
#print axioms Monge.Separated
#print axioms Monge.separation_exists
#print axioms Monge.cost_ray
#print axioms Monge.ray_identity
#print axioms Monge.signal_cost
#print axioms Monge.signal_bounds
#print axioms Monge.signal_nonneg
#print axioms Monge.face_iff
#print axioms Monge.active_atom
#print axioms Monge.face_order
#print axioms Monge.demoA
#print axioms Monge.demoB
#print axioms Monge.demoCost
#print axioms Monge.demo_balanced
#print axioms Monge.demo_large
#print axioms Monge.demo_optimal
#print axioms Monge.large_pin_misses
#print axioms Monge.target
#print axioms Monge.entry
#print axioms Monge.forward
#print axioms Monge.step
#print axioms Monge.orderKey
#print axioms Monge.arc
#print axioms Monge.gap_one
#print axioms Monge.gap_two
#print axioms Monge.forward_gap
#print axioms Monge.ramp_zero
#print axioms Monge.ramp_positive
#print axioms Monge.entry_diag
#print axioms Monge.entry_cases
#print axioms Monge.weight
#print axioms Monge.weight_pos
#print axioms Monge.weight_nonneg
#print axioms Monge.far_decreases
#print axioms Monge.near_structure
#print axioms Monge.arc_order
#print axioms Monge.arc_unique
#print axioms Monge.half_weight
#print axioms Monge.energy
#print axioms Monge.before
#print axioms Monge.flank
#print axioms Monge.split_row
#print axioms Monge.isolate_flank
#print axioms Monge.samples
#print axioms Monge.samples_eq
#print axioms Monge.no_peak
#print axioms Monge.near_zero
#print axioms Monge.samples_kernel
#print axioms Monge.samples_injective
#print axioms Monge.compressed_inverse
#print axioms Monge.sampleMap
#print axioms Monge.signed_solution
#print axioms Monge.quotaMap
#print axioms Monge.nonzero_kernel
#print axioms Monge.perturb
#print axioms Monge.Transcript
#print axioms Monge.transcript_iff
#print axioms Monge.query_lower
#print axioms Monge.Observed
#print axioms Monge.observed_iff
#print axioms Monge.inverse_iff
#print axioms Monge.target_injective
#print axioms Monge.consistency
#print axioms Monge.design_size
