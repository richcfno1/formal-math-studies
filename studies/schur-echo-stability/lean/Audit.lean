import Main

/-! Definitions, statements, and complete dependency reports. -/

-- Recursion
#print Echo.up
#print Echo.seed
#print Echo.pair
#print Echo.P
#print Echo.Q
#print Echo.D
#check Echo.stepP
#check Echo.stepQ
#check Echo.support
#check Echo.leading
#check Echo.initial
#check Echo.constantTerm
#print Echo.lag
#check Echo.symmetric
#check Echo.lag_bound
#print Echo.row
#print Echo.Fit
#print Echo.Box
#print Echo.Caps
#check Echo.dpos

-- Rows
#check Echo.reversed
#check Echo.reflect_row
#check Echo.shifted
#check Echo.rowP
#check Echo.rowQ
#check Echo.shorter
#check Echo.orthogonal
#check Echo.last_column

-- Contrast
#print Echo.form
#check Echo.swap
#check Echo.annihilate
#check Echo.evaluate
#check Echo.difference
#check Echo.scale
#check Echo.contrast
#check Echo.directed

-- Energy
#print Echo.Positive
#check Echo.reduce_size
#check Echo.pd_short
#check Echo.on_monic
#check Echo.monic_energy
#check Echo.form_sub
#check Echo.residual
#check Echo.psd
#check Echo.positive_of_fit

-- Inverse
#print Echo.agree
#check Echo.model_agree
#check Echo.same_fit
#print Echo.next
#print Echo.solve
#check Echo.unchanged
#check Echo.extend_fit
#check Echo.inverse_prefix
#check Echo.decode_positive

-- Synthesis
#check Echo.transfer_fit
#check Echo.leading_row
#check Echo.realize
#check Echo.unique_moments
#check Echo.pd_equiv

-- Majorant
#check Echo.inside
#check Echo.cap_box
#check Echo.cap_pos
#check Echo.D_bound
#check Echo.coeff_nonneg
#check Echo.triangle
#check Echo.coeff_bound
#check Echo.form_nonneg
#check Echo.majorize

-- Bound
#print Echo.cost
#print Echo.Admissible
#print Echo.Noise
#print Echo.Weights
#check Echo.prefix_box
#check Echo.prefix_caps
#check Echo.admitted
#check Echo.cost_nonneg
#check Echo.chord_bound
#check Echo.simultaneous_bound

-- Continuity
#print Echo.ContinuousPath
#check Echo.sum_ct
#check Echo.row_ct
#check Echo.form_ct
#check Echo.up_ct
#check Echo.poly_ct
#check Echo.path_regular

-- Perturb
#print Echo.move
#print Echo.response
#check Echo.base
#check Echo.local_decode
#check Echo.interior
#check Echo.inward
#check Echo.near_admissible

-- Sharp
#check Echo.slope_continuous
#check Echo.exact_slope
#check Echo.joint_limit
#check Echo.saturate

-- Transfer
#print Echo.errors
#print Echo.deviations
#print Echo.PowerLaw
#print Echo.Output
#print Echo.Controls
#check Echo.error_limit
#check Echo.transfer

-- Kernel
#print Echo.pulse
#print Echo.K
#check Echo.pulse_weights
#check Echo.resolve_lag
#check Echo.resolve_row
#check Echo.kernel_action
#print Echo.aggregate
#print Echo.loadings
#check Echo.adjoint
#check Echo.positive_loadings

-- Quadratic
#print Echo.spent
#print Echo.penalty
#print Echo.factor
#check Echo.spent_power
#check Echo.penalty_output
#check Echo.energy_iff
#check Echo.exact_energy

-- Diagonal
#check Echo.pulse_below
#check Echo.lower_triangular
#check Echo.diagonal_entry
#print Echo.flat
#check Echo.flat_weights
#print Echo.mass
#check Echo.flat_row
#check Echo.flat_identity

-- Growth
#check Echo.masses_equal
#check Echo.advance
#check Echo.positive_mass
#check Echo.concentration
#print Echo.gain
#check Echo.envelope
#print Echo.odds
#check Echo.gain_product
#check Echo.exponential

-- Summability
#check Echo.uniform_cap
#check Echo.odds_low
#check Echo.product_lower
#check Echo.sum_lower
#check Echo.bounded_iff_sum

-- Main
#print Echo.Guarantee
#check Echo.exact_cost
#check Echo.optimal_vector
#check Echo.all_orders
#check Echo.first_two

#print axioms Echo.stepP
#print axioms Echo.stepQ
#print axioms Echo.support
#print axioms Echo.leading
#print axioms Echo.initial
#print axioms Echo.constantTerm
#print axioms Echo.symmetric
#print axioms Echo.lag_bound
#print axioms Echo.dpos
#print axioms Echo.reversed
#print axioms Echo.reflect_row
#print axioms Echo.shifted
#print axioms Echo.rowP
#print axioms Echo.rowQ
#print axioms Echo.shorter
#print axioms Echo.orthogonal
#print axioms Echo.last_column
#print axioms Echo.swap
#print axioms Echo.annihilate
#print axioms Echo.evaluate
#print axioms Echo.difference
#print axioms Echo.scale
#print axioms Echo.contrast
#print axioms Echo.directed
#print axioms Echo.reduce_size
#print axioms Echo.pd_short
#print axioms Echo.on_monic
#print axioms Echo.monic_energy
#print axioms Echo.form_sub
#print axioms Echo.residual
#print axioms Echo.psd
#print axioms Echo.positive_of_fit
#print axioms Echo.model_agree
#print axioms Echo.same_fit
#print axioms Echo.unchanged
#print axioms Echo.extend_fit
#print axioms Echo.inverse_prefix
#print axioms Echo.decode_positive
#print axioms Echo.transfer_fit
#print axioms Echo.leading_row
#print axioms Echo.realize
#print axioms Echo.unique_moments
#print axioms Echo.pd_equiv
#print axioms Echo.inside
#print axioms Echo.cap_box
#print axioms Echo.cap_pos
#print axioms Echo.D_bound
#print axioms Echo.coeff_nonneg
#print axioms Echo.triangle
#print axioms Echo.coeff_bound
#print axioms Echo.form_nonneg
#print axioms Echo.majorize
#print axioms Echo.prefix_box
#print axioms Echo.prefix_caps
#print axioms Echo.admitted
#print axioms Echo.cost_nonneg
#print axioms Echo.chord_bound
#print axioms Echo.simultaneous_bound
#print axioms Echo.sum_ct
#print axioms Echo.row_ct
#print axioms Echo.form_ct
#print axioms Echo.up_ct
#print axioms Echo.poly_ct
#print axioms Echo.path_regular
#print axioms Echo.base
#print axioms Echo.local_decode
#print axioms Echo.interior
#print axioms Echo.inward
#print axioms Echo.near_admissible
#print axioms Echo.slope_continuous
#print axioms Echo.exact_slope
#print axioms Echo.joint_limit
#print axioms Echo.saturate
#print axioms Echo.error_limit
#print axioms Echo.transfer
#print axioms Echo.pulse_weights
#print axioms Echo.resolve_lag
#print axioms Echo.resolve_row
#print axioms Echo.kernel_action
#print axioms Echo.adjoint
#print axioms Echo.positive_loadings
#print axioms Echo.spent_power
#print axioms Echo.penalty_output
#print axioms Echo.energy_iff
#print axioms Echo.exact_energy
#print axioms Echo.pulse_below
#print axioms Echo.lower_triangular
#print axioms Echo.diagonal_entry
#print axioms Echo.flat_weights
#print axioms Echo.flat_row
#print axioms Echo.flat_identity
#print axioms Echo.masses_equal
#print axioms Echo.advance
#print axioms Echo.positive_mass
#print axioms Echo.concentration
#print axioms Echo.envelope
#print axioms Echo.gain_product
#print axioms Echo.exponential
#print axioms Echo.uniform_cap
#print axioms Echo.odds_low
#print axioms Echo.product_lower
#print axioms Echo.sum_lower
#print axioms Echo.bounded_iff_sum
#print axioms Echo.exact_cost
#print axioms Echo.optimal_vector
#print axioms Echo.all_orders
#print axioms Echo.first_two
