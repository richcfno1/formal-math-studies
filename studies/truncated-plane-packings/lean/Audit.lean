import Main

/-! Definitions, main statements and axiom dependencies of every named proof. -/

#print PlanePack.slice
#print PlanePack.side
#print PlanePack.deg
#print PlanePack.load
#print PlanePack.score
#print PlanePack.Linear
#print PlanePack.Star
#print PlanePack.Family
#print PlanePack.Plane
#print PlanePack.Packing
#print PlanePack.Exact
#print PlanePack.Repair
#print PlanePack.slack
#print PlanePack.Margin
#print PlanePack.recover
#print PlanePack.Hollow
#print PlanePack.pad
#print PlanePack.Peaks
#print PlanePack.top
#print PlanePack.total
#print PlanePack.Flat
#print PlanePack.Sparse
#print PlanePack.collisions
#print PlanePack.shortfall
#print PlanePack.value
#print PlanePack.Abundant
#print PlanePack.penalty
#print PlanePack.Concentrated
#print PlanePack.free
#print PlanePack.count
#print PlanePack.pick
#print PlanePack.remainder
#print PlanePack.bank
#print PlanePack.sign
#print PlanePack.transfer
#print PlanePack.DistinctPairs
#print PlanePack.Sidon
#print PlanePack.forbidden
#print PlanePack.row
#print PlanePack.net
#print PlanePack.arc
#print PlanePack.lower
#print PlanePack.upper
#print PlanePack.leakage

#check PlanePack.reconstruction
#check PlanePack.profile
#check PlanePack.deletion_exact
#check PlanePack.deletion_bound
#check PlanePack.optimal_iff
#check PlanePack.stability
#check PlanePack.uniform_iff
#check PlanePack.nonflat_gain
#check PlanePack.isolated_top
#check PlanePack.first_gap
#check PlanePack.first_rigidity
#check PlanePack.runner_up
#check PlanePack.second_gap
#check PlanePack.absolute_bound
#check PlanePack.local_stability
#check PlanePack.completion
#check PlanePack.side_size
#check PlanePack.total_flat
#check PlanePack.total_sparse
#check PlanePack.net_plane
#check PlanePack.attain_both
#check PlanePack.unbounded

#print axioms PlanePack.mem_slice
#print axioms PlanePack.slice_subset
#print axioms PlanePack.in_side
#print axioms PlanePack.side_witness
#print axioms PlanePack.load_if
#print axioms PlanePack.load_const
#print axioms PlanePack.deg_if
#print axioms PlanePack.deg_pos
#print axioms PlanePack.deg_nonneg
#print axioms PlanePack.side_sum
#print axioms PlanePack.deg_sum
#print axioms PlanePack.side_pair
#print axioms PlanePack.pair_sum
#print axioms PlanePack.collision
#print axioms PlanePack.color_sum
#print axioms PlanePack.scan
#print axioms PlanePack.count_scan
#print axioms PlanePack.degree_bound
#print axioms PlanePack.order_pos
#print axioms PlanePack.size_cap
#print axioms PlanePack.some_part
#print axioms PlanePack.dimension
#print axioms PlanePack.q_two
#print axioms PlanePack.load_nonneg
#print axioms PlanePack.row_equation
#print axioms PlanePack.count_equation
#print axioms PlanePack.slack_row
#print axioms PlanePack.slack_count
#print axioms PlanePack.local_row
#print axioms PlanePack.weight_cap
#print axioms PlanePack.local_vertex
#print axioms PlanePack.absolute_bound
#print axioms PlanePack.deficit_one
#print axioms PlanePack.size_weight
#print axioms PlanePack.near_size
#print axioms PlanePack.first_gap
#print axioms PlanePack.first_rigidity
#print axioms PlanePack.constant_matching
#print axioms PlanePack.second_defect
#print axioms PlanePack.pair_charge
#print axioms PlanePack.max_excess
#print axioms PlanePack.excess_size
#print axioms PlanePack.second_gap
#print axioms PlanePack.full_value
#print axioms PlanePack.runner_up
#print axioms PlanePack.short_order
#print axioms PlanePack.short_degree
#print axioms PlanePack.margin
#print axioms PlanePack.at_least_q
#print axioms PlanePack.defect_moment
#print axioms PlanePack.side_size
#print axioms PlanePack.plane_side
#print axioms PlanePack.regular
#print axioms PlanePack.thin
#print axioms PlanePack.slice_image
#print axioms PlanePack.side_mono
#print axioms PlanePack.projected
#print axioms PlanePack.exists_other
#print axioms PlanePack.slice_total
#print axioms PlanePack.repair_exists
#print axioms PlanePack.repair_missing
#print axioms PlanePack.repair_new
#print axioms PlanePack.repair_compatible
#print axioms PlanePack.repair_insert
#print axioms PlanePack.repair_forced
#print axioms PlanePack.completion
#print axioms PlanePack.margin_load
#print axioms PlanePack.margin_cap
#print axioms PlanePack.local_stability
#print axioms PlanePack.recovery
#print axioms PlanePack.slice_score
#print axioms PlanePack.recovered_load
#print axioms PlanePack.recovered_total
#print axioms PlanePack.recovered_packing
#print axioms PlanePack.erase_total
#print axioms PlanePack.erase_load
#print axioms PlanePack.pad_hollow
#print axioms PlanePack.hollow_pad
#print axioms PlanePack.restrict_hollow
#print axioms PlanePack.hollow_scores
#print axioms PlanePack.outside_zero
#print axioms PlanePack.peaks_exist
#print axioms PlanePack.top_pos
#print axioms PlanePack.total_unique
#print axioms PlanePack.total_lower
#print axioms PlanePack.total_flat
#print axioms PlanePack.collision_total
#print axioms PlanePack.collision_bound
#print axioms PlanePack.collision_exact
#print axioms PlanePack.total_upper
#print axioms PlanePack.total_sparse
#print axioms PlanePack.denominator
#print axioms PlanePack.ratio
#print axioms PlanePack.reserve
#print axioms PlanePack.abundant_small
#print axioms PlanePack.summed_scores
#print axioms PlanePack.penalty_identity
#print axioms PlanePack.penalty_nonneg
#print axioms PlanePack.penalty_zero
#print axioms PlanePack.deletion_bound
#print axioms PlanePack.optimal_iff
#print axioms PlanePack.low_weight
#print axioms PlanePack.high_weight
#print axioms PlanePack.low_weight_iff
#print axioms PlanePack.high_weight_iff
#print axioms PlanePack.pick_free_mass
#print axioms PlanePack.picked_mass
#print axioms PlanePack.pick_sum
#print axioms PlanePack.pick_cost
#print axioms PlanePack.pick_bound
#print axioms PlanePack.free_pos
#print axioms PlanePack.rest_pos
#print axioms PlanePack.rest_sum
#print axioms PlanePack.load_extension
#print axioms PlanePack.bank_margin
#print axioms PlanePack.solo_fiber
#print axioms PlanePack.bank_hole
#print axioms PlanePack.bank_peak
#print axioms PlanePack.score_cap
#print axioms PlanePack.deletion_exact
#print axioms PlanePack.subfamily
#print axioms PlanePack.remaining
#print axioms PlanePack.sign_range
#print axioms PlanePack.transfer_sum
#print axioms PlanePack.full_transfer
#print axioms PlanePack.transfer_feasible
#print axioms PlanePack.transfer_gain
#print axioms PlanePack.nonflat_gain
#print axioms PlanePack.uniform_size
#print axioms PlanePack.uniform_iff
#print axioms PlanePack.pairs_sparse
#print axioms PlanePack.collinear_flat
#print axioms PlanePack.collinear_exists
#print axioms PlanePack.avoid
#print axioms PlanePack.fresh
#print axioms PlanePack.sidon_add
#print axioms PlanePack.sidon_exists
#print axioms PlanePack.row_inj
#print axioms PlanePack.same
#print axioms PlanePack.one_equal
#print axioms PlanePack.row_mem
#print axioms PlanePack.net_plane
#print axioms PlanePack.arc_card
#print axioms PlanePack.arc_sub
#print axioms PlanePack.chord
#print axioms PlanePack.sparse_arc
#print axioms PlanePack.sparse_exists
#print axioms PlanePack.prime_plane
#print axioms PlanePack.stability
#print axioms PlanePack.exact_unique
#print axioms PlanePack.profile
#print axioms PlanePack.reconstruction
#print axioms PlanePack.isolated_top
#print axioms PlanePack.attain_both
#print axioms PlanePack.unbounded
