import Main

/-! Definitions, statements, and complete dependency reports. -/

-- Gas
#print Shearer.Free
#print Shearer.away
#print Shearer.Z
#print Shearer.Interior
#print Shearer.Closed
#print Shearer.ray

-- Deletion
#check Shearer.away_sub
#check Shearer.free_insert
#check Shearer.Z_empty
#check Shearer.Z_insert
#check Shearer.Z_anti

-- Angular
#check Shearer.angular_chain
#check Shearer.relative_deletion
#check Shearer.interior_norm
#check Shearer.phase_norm
#check Shearer.phase

-- Boundary
#check Shearer.ray_continuous
#check Shearer.ray_at_zero
#check Shearer.singleton_eval
#print Shearer.Boundary
#check Shearer.boundary_crossing
#check Shearer.proper_positive
#check Shearer.boundary_exists
#check Shearer.boundary_unit
#check Shearer.boundary_interior
#check Shearer.boundary_stability
#check Shearer.boundary_unique

-- Sharp
#check Shearer.edge_univ
#check Shearer.edge_eval
#check Shearer.edge_boundary
#print Shearer.edgeArc
#check Shearer.edge_arc_exact
#check Shearer.exponent_sharp
#check Shearer.no_linear_bound
#check Shearer.constant_sharp

-- PathBound
#print Shearer.Route
#print Shearer.extendQuot
#print Shearer.crossGap
#check Shearer.cross_edge
#check Shearer.cross_nonedge
#check Shearer.cross_quot
#check Shearer.extend_anti
#check Shearer.cross_step
#check Shearer.cross_edge_bound
#check Shearer.cross_route
#check Shearer.pair_bound

-- Distance
#check Shearer.route_support
#check Shearer.prefix_strict
#check Shearer.nearest_route

-- Thinning
#print Shearer.mass
#check Shearer.mass_zero
#check Shearer.mass_one
#check Shearer.mass_nonneg
#check Shearer.mass_incidence
#check Shearer.mass_step
#check Shearer.thinning_swap
#check Shearer.thinning_layers
#check Shearer.thinning

-- Layers
#print Shearer.Tail
#check Shearer.layer_bound
#check Shearer.local_gap
#check Shearer.radial_remainder
#check Shearer.radial_full
#check Shearer.radial_sub

-- Simplicity
#check Shearer.reciprocal_derivative
#check Shearer.boundary_nonempty
#check Shearer.ray_derivative
#check Shearer.ray_simple

-- Reinsert
#print Shearer.PairTest
#print Shearer.CanReturn
#check Shearer.boundary_closed
#check Shearer.pair_sdiff
#check Shearer.return_pair
#check Shearer.return_vertex
#check Shearer.pair_return
#check Shearer.diameter_returns
#check Shearer.full_tail
#print Shearer.Peak
#check Shearer.peak_tail
#check Shearer.peak_mass
#check Shearer.peak_positive

-- Annulus
#check Shearer.reciprocal_identity
#check Shearer.annulus_scalar
#check Shearer.peak_phase
#check Shearer.ray_outside
#check Shearer.pair_local
#check Shearer.pair_gap
#check Shearer.weighted_gap

-- Separation
#check Shearer.union_bound
#print Shearer.I
#print Shearer.First
#check Shearer.real_eval
#check Shearer.normalized_root
#check Shearer.constant_first
#check Shearer.first_exists
#check Shearer.first_unique
#check Shearer.first_boundary
#check Shearer.first_size
#check Shearer.complex_separation
#check Shearer.reciprocal_separation
#check Shearer.order_distance
#check Shearer.order_separation

-- Blowup
#print Shearer.blow
#check Shearer.blow_lift
#check Shearer.blow_connected
#check Shearer.blow_dist
#check Shearer.blow_dist_lower
#check Shearer.blow_card_eq
#check Shearer.blow_card
#check Shearer.Z_on_set
#print Shearer.fiberWeight
#check Shearer.blow_restrict
#check Shearer.blow_const
#check Shearer.blow_Z

-- TunnelGraph
#check Shearer.Z_split
#print Shearer.pathWeight
#print Shearer.armPoly
#print Shearer.arm
#check Shearer.arm_value
#check Shearer.both_arms
#check Shearer.path_factor
#check Shearer.path_length
#check Shearer.path_diameter

-- SuperTransfer
#print Shearer.half
#check Shearer.half_step
#check Shearer.half_continuous
#check Shearer.half_one
#check Shearer.half_below
#check Shearer.half_extend
#check Shearer.half_above
#check Shearer.half_sandwich
#check Shearer.half_scale
#check Shearer.half_left
#check Shearer.half_right

-- Tunnel
#print Shearer.tunnelValue
#check Shearer.tunnel_eval
#check Shearer.tunnel_continuous
#check Shearer.tunnel_neg
#check Shearer.tunnel_bulk
#check Shearer.tunnel_scale
#check Shearer.tunnel_left
#check Shearer.tunnel_right
#check Shearer.path_tunnelling_scaled
#check Shearer.path_tunnelling

-- Examples
#print Shearer.sizes
#print Shearer.bar
#check Shearer.sizes_pos
#check Shearer.bar_size
#check Shearer.bar_connected
#check Shearer.bar_diameter
#check Shearer.scaled_weights
#check Shearer.bar_eval
#check Shearer.real_zero
#check Shearer.first_before
#check Shearer.bar_roots

-- Degree
#check Shearer.degree_ratio
#check Shearer.degree_criterion
#check Shearer.degree_first

-- Corridor
#check Shearer.level_at
#check Shearer.longest
#check Shearer.closed_corridor

-- Extremes
#print Shearer.RealGap
#print Shearer.envelope
#check Shearer.envelope_at
#check Shearer.envelope_pos
#check Shearer.plane_separation
#check Shearer.real_separation
#check Shearer.real_order
#check Shearer.width_cost
#check Shearer.charge_width
#check Shearer.plane_envelope
#check Shearer.envelope_lower
#check Shearer.bar_gap
#check Shearer.fit_parameters
#check Shearer.fit_cost
#check Shearer.envelope_upper

-- EnvelopeLog
#print Shearer.centre
#check Shearer.log_envelope

-- Rates
#check Shearer.modulus_envelope
#check Shearer.log_cost
#check Shearer.modulus_rate
#check Shearer.gap_pos
#check Shearer.squared_cost
#check Shearer.real_rate_lower
#check Shearer.plane_rate
#check Shearer.real_rate_upper

-- Attainment
#print Shearer.familyPoly
#print Shearer.candidateRoots
#check Shearer.candidate_finite
#check Shearer.family_representation
#check Shearer.candidate_mem
#print Shearer.PlaneGap
#print Shearer.ModulusGap
#check Shearer.real_plane
#check Shearer.real_modulus
#check Shearer.plane_finite
#check Shearer.modulus_finite
#check Shearer.gap_finite
#check Shearer.attained_of_finite
#check Shearer.gap_min
#check Shearer.plane_min
#check Shearer.modulus_min

-- Main
#check Shearer.plane_to_modulus
#check Shearer.plane_estimate
#check Shearer.modulus_estimate
#check Shearer.extremal_gaps

#print axioms Shearer.away_sub
#print axioms Shearer.free_insert
#print axioms Shearer.Z_empty
#print axioms Shearer.Z_insert
#print axioms Shearer.Z_anti
#print axioms Shearer.angular_chain
#print axioms Shearer.relative_deletion
#print axioms Shearer.interior_norm
#print axioms Shearer.phase_norm
#print axioms Shearer.phase
#print axioms Shearer.ray_continuous
#print axioms Shearer.ray_at_zero
#print axioms Shearer.singleton_eval
#print axioms Shearer.boundary_crossing
#print axioms Shearer.proper_positive
#print axioms Shearer.boundary_exists
#print axioms Shearer.boundary_unit
#print axioms Shearer.boundary_interior
#print axioms Shearer.boundary_stability
#print axioms Shearer.boundary_unique
#print axioms Shearer.edge_univ
#print axioms Shearer.edge_eval
#print axioms Shearer.edge_boundary
#print axioms Shearer.edge_arc_exact
#print axioms Shearer.exponent_sharp
#print axioms Shearer.no_linear_bound
#print axioms Shearer.constant_sharp
#print axioms Shearer.cross_edge
#print axioms Shearer.cross_nonedge
#print axioms Shearer.cross_quot
#print axioms Shearer.extend_anti
#print axioms Shearer.cross_step
#print axioms Shearer.cross_edge_bound
#print axioms Shearer.cross_route
#print axioms Shearer.pair_bound
#print axioms Shearer.route_support
#print axioms Shearer.prefix_strict
#print axioms Shearer.nearest_route
#print axioms Shearer.mass_zero
#print axioms Shearer.mass_one
#print axioms Shearer.mass_nonneg
#print axioms Shearer.mass_incidence
#print axioms Shearer.mass_step
#print axioms Shearer.thinning_swap
#print axioms Shearer.thinning_layers
#print axioms Shearer.thinning
#print axioms Shearer.layer_bound
#print axioms Shearer.local_gap
#print axioms Shearer.radial_remainder
#print axioms Shearer.radial_full
#print axioms Shearer.radial_sub
#print axioms Shearer.reciprocal_derivative
#print axioms Shearer.boundary_nonempty
#print axioms Shearer.ray_derivative
#print axioms Shearer.ray_simple
#print axioms Shearer.boundary_closed
#print axioms Shearer.pair_sdiff
#print axioms Shearer.return_pair
#print axioms Shearer.return_vertex
#print axioms Shearer.pair_return
#print axioms Shearer.diameter_returns
#print axioms Shearer.full_tail
#print axioms Shearer.peak_tail
#print axioms Shearer.peak_mass
#print axioms Shearer.peak_positive
#print axioms Shearer.reciprocal_identity
#print axioms Shearer.annulus_scalar
#print axioms Shearer.peak_phase
#print axioms Shearer.ray_outside
#print axioms Shearer.pair_local
#print axioms Shearer.pair_gap
#print axioms Shearer.weighted_gap
#print axioms Shearer.union_bound
#print axioms Shearer.real_eval
#print axioms Shearer.normalized_root
#print axioms Shearer.constant_first
#print axioms Shearer.first_exists
#print axioms Shearer.first_unique
#print axioms Shearer.first_boundary
#print axioms Shearer.first_size
#print axioms Shearer.complex_separation
#print axioms Shearer.reciprocal_separation
#print axioms Shearer.order_distance
#print axioms Shearer.order_separation
#print axioms Shearer.blow_lift
#print axioms Shearer.blow_connected
#print axioms Shearer.blow_dist
#print axioms Shearer.blow_dist_lower
#print axioms Shearer.blow_card_eq
#print axioms Shearer.blow_card
#print axioms Shearer.Z_on_set
#print axioms Shearer.blow_restrict
#print axioms Shearer.blow_const
#print axioms Shearer.blow_Z
#print axioms Shearer.Z_split
#print axioms Shearer.arm_value
#print axioms Shearer.both_arms
#print axioms Shearer.path_factor
#print axioms Shearer.path_length
#print axioms Shearer.path_diameter
#print axioms Shearer.half_step
#print axioms Shearer.half_continuous
#print axioms Shearer.half_one
#print axioms Shearer.half_below
#print axioms Shearer.half_extend
#print axioms Shearer.half_above
#print axioms Shearer.half_sandwich
#print axioms Shearer.half_scale
#print axioms Shearer.half_left
#print axioms Shearer.half_right
#print axioms Shearer.tunnel_eval
#print axioms Shearer.tunnel_continuous
#print axioms Shearer.tunnel_neg
#print axioms Shearer.tunnel_bulk
#print axioms Shearer.tunnel_scale
#print axioms Shearer.tunnel_left
#print axioms Shearer.tunnel_right
#print axioms Shearer.path_tunnelling_scaled
#print axioms Shearer.path_tunnelling
#print axioms Shearer.sizes_pos
#print axioms Shearer.bar_size
#print axioms Shearer.bar_connected
#print axioms Shearer.bar_diameter
#print axioms Shearer.scaled_weights
#print axioms Shearer.bar_eval
#print axioms Shearer.real_zero
#print axioms Shearer.first_before
#print axioms Shearer.bar_roots
#print axioms Shearer.degree_ratio
#print axioms Shearer.degree_criterion
#print axioms Shearer.degree_first
#print axioms Shearer.level_at
#print axioms Shearer.longest
#print axioms Shearer.closed_corridor
#print axioms Shearer.envelope_at
#print axioms Shearer.envelope_pos
#print axioms Shearer.plane_separation
#print axioms Shearer.real_separation
#print axioms Shearer.real_order
#print axioms Shearer.width_cost
#print axioms Shearer.charge_width
#print axioms Shearer.plane_envelope
#print axioms Shearer.envelope_lower
#print axioms Shearer.bar_gap
#print axioms Shearer.fit_parameters
#print axioms Shearer.fit_cost
#print axioms Shearer.envelope_upper
#print axioms Shearer.log_envelope
#print axioms Shearer.modulus_envelope
#print axioms Shearer.log_cost
#print axioms Shearer.modulus_rate
#print axioms Shearer.gap_pos
#print axioms Shearer.squared_cost
#print axioms Shearer.real_rate_lower
#print axioms Shearer.plane_rate
#print axioms Shearer.real_rate_upper
#print axioms Shearer.candidate_finite
#print axioms Shearer.family_representation
#print axioms Shearer.candidate_mem
#print axioms Shearer.real_plane
#print axioms Shearer.real_modulus
#print axioms Shearer.plane_finite
#print axioms Shearer.modulus_finite
#print axioms Shearer.gap_finite
#print axioms Shearer.attained_of_finite
#print axioms Shearer.gap_min
#print axioms Shearer.plane_min
#print axioms Shearer.modulus_min
#print axioms Shearer.plane_to_modulus
#print axioms Shearer.plane_estimate
#print axioms Shearer.modulus_estimate
#print axioms Shearer.extremal_gaps
