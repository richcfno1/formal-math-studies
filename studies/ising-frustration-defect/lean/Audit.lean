import Main

/-! Definitions, statements, and complete dependency reports. -/

-- Characters
#print Frustration.Spin
#print Frustration.unitSpin
#print Frustration.bundle
#check Frustration.sign_abs
#check Frustration.spin_abs
#print Frustration.Represents
#print Frustration.Irred
#print Frustration.reps
#print Frustration.atoms
#check Frustration.mem_reps
#check Frustration.mem_atoms
#check Frustration.atom_below
#check Frustration.neutral_diff
#check Frustration.no_loop
#print Frustration.avg
#check Frustration.avg_const
#check Frustration.avg_mul
#check Frustration.mul_avg
#check Frustration.avg_sub
#check Frustration.avg_sum
#check Frustration.avg_comm
#check Frustration.avg_shift
#check Frustration.avg_mono
#check Frustration.avg_nonneg
#check Frustration.orthogonal

-- Replicas
#print Frustration.weight
#print Frustration.moment
#print Frustration.part
#print Frustration.corr
#print Frustration.gap
#check Frustration.fourier
#check Frustration.high_temp
#check Frustration.part_series
#print Frustration.shortfall
#print Frustration.price
#print Frustration.active
#print Frustration.rest
#print Frustration.kernel
#check Frustration.core_cost
#check Frustration.doubled
#print Frustration.term
#check Frustration.replica_identity

-- Control
#print Frustration.Window
#print Frustration.floorFactor
#print Frustration.roofFactor
#print Frustration.doubleWeight
#print Frustration.cycles
#check Frustration.t_nonneg
#check Frustration.t_window
#check Frustration.price_piece_nonneg
#check Frustration.price_nonneg
#check Frustration.sq_bound
#check Frustration.floor_pos
#check Frustration.roof_one
#check Frustration.active_range
#check Frustration.rest_range
#check Frustration.rest_prod
#check Frustration.kernel_nonneg
#check Frustration.double_nonneg
#check Frustration.term_nonneg
#check Frustration.term_lower
#check Frustration.term_upper
#check Frustration.part_pos

-- Defect
#check Frustration.pack_reps
#check Frustration.defect_lower
#check Frustration.defect_upper
#check Frustration.gap_factor
#check Frustration.gap_sandwich
#check Frustration.gap_nonneg
#check Frustration.domination
#check Frustration.gap_zero
#check Frustration.saturation
#check Frustration.absolute_saturation

-- Consistency
#print Frustration.Visible
#print Frustration.Width
#print Frustration.Consistent
#check Frustration.trivial_rep
#check Frustration.own_atom
#check Frustration.width_bound
#check Frustration.erase_rep
#check Frustration.circuits_suffice
#check Frustration.recover_signs
#check Frustration.signs_characterization

-- Inverse
#print Frustration.MatchesSigns
#check Frustration.piece_control
#check Frustration.signed_square
#check Frustration.positive_on_strong
#check Frustration.strong_product
#check Frustration.align_strong
#check Frustration.reconstruct
#print Frustration.loss
#print Frustration.scale
#check Frustration.scale_pos
#check Frustration.inverse_bound
#check Frustration.gauge_covariance
#check Frustration.global_rigidity

-- Circuit
#print Frustration.Circuit
#check Frustration.circuit_visible
#check Frustration.circuit_reps
#check Frustration.circuit_formula
#print Frustration.coord
#print Frustration.star
#check Frustration.coords_independent
#check Frustration.star_full
#check Frustration.star_circuit

-- Sharpness
#print Frustration.Frustrated
#print Frustration.reversedAt
#check Frustration.one_reversal
#check Frustration.frustrated_distance
#check Frustration.erase_sign
#check Frustration.circuit_loss
#check Frustration.model_sharp
#check Frustration.exponent_obstruction

-- Rates
#check Frustration.factor_limit
#check Frustration.part_limit
#check Frustration.cycle_limit
#check Frustration.transfer

-- Main
#print Frustration.ray
#print Frustration.initial
#check Frustration.ray_zero
#check Frustration.ray_admissible
#check Frustration.atom_ray
#check Frustration.monomial_limit
#check Frustration.leading_defect

#print axioms Frustration.sign_abs
#print axioms Frustration.spin_abs
#print axioms Frustration.mem_reps
#print axioms Frustration.mem_atoms
#print axioms Frustration.atom_below
#print axioms Frustration.neutral_diff
#print axioms Frustration.no_loop
#print axioms Frustration.avg_const
#print axioms Frustration.avg_mul
#print axioms Frustration.mul_avg
#print axioms Frustration.avg_sub
#print axioms Frustration.avg_sum
#print axioms Frustration.avg_comm
#print axioms Frustration.avg_shift
#print axioms Frustration.avg_mono
#print axioms Frustration.avg_nonneg
#print axioms Frustration.orthogonal
#print axioms Frustration.fourier
#print axioms Frustration.high_temp
#print axioms Frustration.part_series
#print axioms Frustration.core_cost
#print axioms Frustration.doubled
#print axioms Frustration.replica_identity
#print axioms Frustration.t_nonneg
#print axioms Frustration.t_window
#print axioms Frustration.price_piece_nonneg
#print axioms Frustration.price_nonneg
#print axioms Frustration.sq_bound
#print axioms Frustration.floor_pos
#print axioms Frustration.roof_one
#print axioms Frustration.active_range
#print axioms Frustration.rest_range
#print axioms Frustration.rest_prod
#print axioms Frustration.kernel_nonneg
#print axioms Frustration.double_nonneg
#print axioms Frustration.term_nonneg
#print axioms Frustration.term_lower
#print axioms Frustration.term_upper
#print axioms Frustration.part_pos
#print axioms Frustration.pack_reps
#print axioms Frustration.defect_lower
#print axioms Frustration.defect_upper
#print axioms Frustration.gap_factor
#print axioms Frustration.gap_sandwich
#print axioms Frustration.gap_nonneg
#print axioms Frustration.domination
#print axioms Frustration.gap_zero
#print axioms Frustration.saturation
#print axioms Frustration.absolute_saturation
#print axioms Frustration.trivial_rep
#print axioms Frustration.own_atom
#print axioms Frustration.width_bound
#print axioms Frustration.erase_rep
#print axioms Frustration.circuits_suffice
#print axioms Frustration.recover_signs
#print axioms Frustration.signs_characterization
#print axioms Frustration.piece_control
#print axioms Frustration.signed_square
#print axioms Frustration.positive_on_strong
#print axioms Frustration.strong_product
#print axioms Frustration.align_strong
#print axioms Frustration.reconstruct
#print axioms Frustration.scale_pos
#print axioms Frustration.inverse_bound
#print axioms Frustration.gauge_covariance
#print axioms Frustration.global_rigidity
#print axioms Frustration.circuit_visible
#print axioms Frustration.circuit_reps
#print axioms Frustration.circuit_formula
#print axioms Frustration.coords_independent
#print axioms Frustration.star_full
#print axioms Frustration.star_circuit
#print axioms Frustration.one_reversal
#print axioms Frustration.frustrated_distance
#print axioms Frustration.erase_sign
#print axioms Frustration.circuit_loss
#print axioms Frustration.model_sharp
#print axioms Frustration.exponent_obstruction
#print axioms Frustration.factor_limit
#print axioms Frustration.part_limit
#print axioms Frustration.cycle_limit
#print axioms Frustration.transfer
#print axioms Frustration.ray_zero
#print axioms Frustration.ray_admissible
#print axioms Frustration.atom_ray
#print axioms Frustration.monomial_limit
#print axioms Frustration.leading_defect
