import Main

/-! Mathematical definitions, main statements and every named proof. -/

#print OddCut.Prob
#print OddCut.bit
#print OddCut.avg
#print OddCut.mass
#print OddCut.I
#print OddCut.nx
#print OddCut.pv
#print OddCut.Near
#print OddCut.seam
#print OddCut.Free
#print OddCut.Bip
#print OddCut.Saturated
#print OddCut.Frame
#print OddCut.Label
#print OddCut.Sparse
#print OddCut.MinDeg
#print OddCut.supp
#print OddCut.Kernel
#print OddCut.Dense
#print OddCut.RingModel
#print OddCut.full
#print OddCut.cell
#print OddCut.size
#print OddCut.slack
#print OddCut.low
#print OddCut.high
#print OddCut.link
#print OddCut.mono
#print OddCut.loss
#print OddCut.joint
#print OddCut.arc
#print OddCut.piece
#print OddCut.Block
#print OddCut.hole
#print OddCut.missing
#print OddCut.bottom
#print OddCut.discrepancy
#print OddCut.balanced
#print OddCut.adjacent
#print OddCut.distance
#print OddCut.part
#print OddCut.slice
#print OddCut.Core
#print OddCut.Binary
#print OddCut.group7
#print OddCut.first6
#print OddCut.edge7
#print OddCut.weights7
#print OddCut.Fixed
#print OddCut.Region
#print OddCut.matchProb
#print OddCut.minority
#print OddCut.cap
#print OddCut.crown
#print OddCut.span
#print OddCut.segment
#print OddCut.value
#print OddCut.BinaryAt
#print OddCut.binarySize
#print OddCut.fits
#print OddCut.heavy
#print OddCut.lightEdges
#print OddCut.group6
#print OddCut.first5
#print OddCut.weights6
#print OddCut.edge6
#print OddCut.At
#print OddCut.atomicSize
#print OddCut.critical
#print OddCut.deficit
#print OddCut.spread
#print OddCut.peak
#print OddCut.Plan
#print OddCut.removed
#print OddCut.keep
#print OddCut.uniform
#print OddCut.adj
#print OddCut.degree
#print OddCut.directed
#print OddCut.parts
#print OddCut.Blow
#print OddCut.label
#print OddCut.exampleRel
#print OddCut.Minimal

#check OddCut.profile
#check OddCut.spectrum
#check OddCut.lower_degree_spectrum
#check OddCut.distance_bounds
#check OddCut.endpoints
#check OddCut.stability
#check OddCut.simple_bounds
#check OddCut.simple_sharp
#check OddCut.deletion
#check OddCut.binary_minimum
#check OddCut.capacity_minimum
#check OddCut.distinct_thresholds
#check OddCut.binary_boundary
#check OddCut.capacity_boundary
#check OddCut.five_stability
#check OddCut.full_criterion
#check OddCut.complete_cap
#check OddCut.model_lower
#check OddCut.five_coloring
#check OddCut.small_full
#check OddCut.interior_example
#check OddCut.weighted_six
#check OddCut.weighted_five

#print axioms OddCut.bit_true
#print axioms OddCut.bit_false
#print axioms OddCut.bit_dec
#print axioms OddCut.bit_nonneg
#print axioms OddCut.bit_le
#print axioms OddCut.avg_const
#print axioms OddCut.avg_add
#print axioms OddCut.avg_sub
#print axioms OddCut.avg_mul
#print axioms OddCut.avg_sum
#print axioms OddCut.avg_comm
#print axioms OddCut.avg_mono
#print axioms OddCut.avg_le
#print axioms OddCut.avg_nonneg
#print axioms OddCut.avg_eq
#print axioms OddCut.mass_mono
#print axioms OddCut.mass_nonneg
#print axioms OddCut.nx_pv
#print axioms OddCut.pv_nx
#print axioms OddCut.near_rev
#print axioms OddCut.near_next
#print axioms OddCut.near_prev
#print axioms OddCut.no_common
#print axioms OddCut.far_common
#print axioms OddCut.near_unique
#print axioms OddCut.five_places
#print axioms OddCut.next_ne_prev
#print axioms OddCut.opposite_edge
#print axioms OddCut.next_three
#print axioms OddCut.prev_three
#print axioms OddCut.five_sum
#print axioms OddCut.around
#print axioms OddCut.shift_sum
#print axioms OddCut.odd_conflict
#print axioms OddCut.seam_unique
#print axioms OddCut.Free.loop
#print axioms OddCut.Free.insert
#print axioms OddCut.complete_support
#print axioms OddCut.saturated_frame
#print axioms OddCut.label_neighbors
#print axioms OddCut.frame_antichord
#print axioms OddCut.label_far
#print axioms OddCut.sparse_unique
#print axioms OddCut.frame_count
#print axioms OddCut.sparse_mass
#print axioms OddCut.common_mass
#print axioms OddCut.outside_sparse
#print axioms OddCut.frame_subset
#print axioms OddCut.frame_twin
#print axioms OddCut.label_cap
#print axioms OddCut.all_labeled
#print axioms OddCut.five_coloring
#print axioms OddCut.extend
#print axioms OddCut.full_symm
#print axioms OddCut.bounded_by_full
#print axioms OddCut.size_total
#print axioms OddCut.full_row
#print axioms OddCut.slack_nonneg
#print axioms OddCut.missing_row
#print axioms OddCut.mass_small
#print axioms OddCut.adjacent_slack
#print axioms OddCut.mass_large
#print axioms OddCut.degree_limit
#print axioms OddCut.avg_scale
#print axioms OddCut.link_flat
#print axioms OddCut.link_rev
#print axioms OddCut.link_add
#print axioms OddCut.link_sub
#print axioms OddCut.link_mono
#print axioms OddCut.link_nonneg
#print axioms OddCut.link_bound
#print axioms OddCut.link_cap
#print axioms OddCut.full_link
#print axioms OddCut.link_floor
#print axioms OddCut.link_exact
#print axioms OddCut.mono_symm
#print axioms OddCut.arc_nonneg
#print axioms OddCut.sum_joint
#print axioms OddCut.joint_rev
#print axioms OddCut.joint_of
#print axioms OddCut.joint_zero
#print axioms OddCut.loss_eq
#print axioms OddCut.seam_loss
#print axioms OddCut.piece_sum
#print axioms OddCut.joint_pieces
#print axioms OddCut.piece_link
#print axioms OddCut.flip
#print axioms OddCut.oriented
#print axioms OddCut.product_bound
#print axioms OddCut.minority_bound
#print axioms OddCut.imbalance
#print axioms OddCut.conflict_bound
#print axioms OddCut.block_data
#print axioms OddCut.minority_choice
#print axioms OddCut.adjacent_witness
#print axioms OddCut.model_lower
#print axioms OddCut.lower
#print axioms OddCut.hole_pos
#print axioms OddCut.missing_pos
#print axioms OddCut.hole_left
#print axioms OddCut.hole_right
#print axioms OddCut.no_holes
#print axioms OddCut.holes_by_pair
#print axioms OddCut.discrepancy_pos
#print axioms OddCut.discrepancy_zero
#print axioms OddCut.bottom_positions
#print axioms OddCut.bottom_diff
#print axioms OddCut.lower_stability
#print axioms OddCut.model_min_iff
#print axioms OddCut.adjacent_sum
#print axioms OddCut.adjacent_nonneg
#print axioms OddCut.seam_cap
#print axioms OddCut.model_upper
#print axioms OddCut.adjacent_floor
#print axioms OddCut.balanced_window
#print axioms OddCut.hole_tangent
#print axioms OddCut.upper_stability
#print axioms OddCut.model_max_iff
#print axioms OddCut.min_cut
#print axioms OddCut.distance_attained
#print axioms OddCut.distance_le
#print axioms OddCut.distance_bounds
#print axioms OddCut.distance_min
#print axioms OddCut.distance_max
#print axioms OddCut.endpoints
#print axioms OddCut.stability
#print axioms OddCut.link_inside
#print axioms OddCut.slice_sum
#print axioms OddCut.core_block
#print axioms OddCut.core_bound
#print axioms OddCut.positive_distance
#print axioms OddCut.dense_of_model
#print axioms OddCut.full_binary
#print axioms OddCut.full_kernel
#print axioms OddCut.full_model
#print axioms OddCut.atom_sizes
#print axioms OddCut.bottom_data
#print axioms OddCut.bottom_example
#print axioms OddCut.edge7_binary
#print axioms OddCut.edge7_kernel
#print axioms OddCut.edge7_core
#print axioms OddCut.edge7_shape
#print axioms OddCut.edge7_onto
#print axioms OddCut.weights7_prob
#print axioms OddCut.weights7_core
#print axioms OddCut.weights7_small
#print axioms OddCut.weights7_degrees
#print axioms OddCut.interior_data
#print axioms OddCut.interior_example
#print axioms OddCut.necessary
#print axioms OddCut.realize
#print axioms OddCut.spectrum
#print axioms OddCut.lower_degree_spectrum
#print axioms OddCut.reaches_class
#print axioms OddCut.missing_seven
#print axioms OddCut.small_full
#print axioms OddCut.at_least_five
#print axioms OddCut.match_min
#print axioms OddCut.match_conflict
#print axioms OddCut.transversal
#print axioms OddCut.join_cap
#print axioms OddCut.fraction_identity
#print axioms OddCut.full_criterion
#print axioms OddCut.five_certificate
#print axioms OddCut.complete_cap
#print axioms OddCut.six_cap
#print axioms OddCut.segment_range
#print axioms OddCut.segment_data
#print axioms OddCut.segment_least
#print axioms OddCut.segment_fixed
#print axioms OddCut.five_realize
#print axioms OddCut.binary_minimum
#print axioms OddCut.strict_binary_gap
#print axioms OddCut.binary_boundary
#print axioms OddCut.incident
#print axioms OddCut.pair_sqrt
#print axioms OddCut.five_necessary
#print axioms OddCut.atom_joint
#print axioms OddCut.atom_bound
#print axioms OddCut.heavy_model
#print axioms OddCut.heavy_fixed
#print axioms OddCut.weighted_five
#print axioms OddCut.edge6_kernel
#print axioms OddCut.edge6_core
#print axioms OddCut.six_model
#print axioms OddCut.six_fixed
#print axioms OddCut.weighted_six
#print axioms OddCut.capacity_minimum
#print axioms OddCut.critical_equation
#print axioms OddCut.fits_iff
#print axioms OddCut.distinct_thresholds
#print axioms OddCut.pair_spread
#print axioms OddCut.five_stability
#print axioms OddCut.spread_eq
#print axioms OddCut.capacity_boundary
#print axioms OddCut.distance_le_removed
#print axioms OddCut.keep_plan
#print axioms OddCut.deletion
#print axioms OddCut.uniform_prob
#print axioms OddCut.degree_scale
#print axioms OddCut.loss_scale
#print axioms OddCut.adj_supp
#print axioms OddCut.simple_model
#print axioms OddCut.degree_fraction
#print axioms OddCut.distance_scale
#print axioms OddCut.simple_bounds
#print axioms OddCut.blow_card
#print axioms OddCut.blow_size
#print axioms OddCut.blow_attained
#print axioms OddCut.simple_sharp
#print axioms OddCut.profile
