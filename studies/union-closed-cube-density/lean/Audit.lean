import Main

#print Trigger.ClosedMap
#print Trigger.pv
#print Trigger.rows
#print Trigger.event
#print Trigger.bit
#print Trigger.score
#print Trigger.upperOn
#print Trigger.Tests
#print Trigger.StableCheck
#print Trigger.Decr
#print Trigger.cell
#print Trigger.density
#print Trigger.gain
#print Trigger.jump
#print Trigger.pairLo
#print Trigger.pairHi
#print Trigger.levelPair
#print Trigger.increasingOnAxes
#print Trigger.onEvent
#print Trigger.refineBy
#print Trigger.UC
#print Trigger.Up
#print Trigger.mass
#print Trigger.under
#print Trigger.link
#print Trigger.tiny
#print Trigger.Thin
#print Trigger.Scarce
#print Trigger.profile
#print Trigger.edgeSubadd
#print Trigger.forceClosure
#print Trigger.coreRow
#print Trigger.basin
#print Trigger.lowSet
#print Trigger.squareSet
#print Trigger.col
#print Trigger.remWeight
#print Trigger.twoLoss
#print Trigger.extra
#print Trigger.squareGroup
#print Trigger.squareCover
#print Trigger.moving
#print Trigger.pairRegion
#print Trigger.pairGroup
#print Trigger.addEvent
#print Trigger.inside

#check Trigger.single_root_iff
#check Trigger.cube_edge
#check Trigger.third_profile
#check Trigger.force_tests
#check Trigger.thin_of_scarce
#check Trigger.down_edges
#check Trigger.basin_mono
#check Trigger.small_up_mass
#check Trigger.cost_transfer
#check Trigger.generator_bounds
#check Trigger.total_scarce
#check Trigger.block_size
#check Trigger.tail_four
#check Trigger.tail_three
#check Trigger.tail_two
#check Trigger.at_least_seven
#check Trigger.scarce_density
#check Trigger.frankl_density
#check Trigger.pair_check
#check Trigger.shape_cost
#check Trigger.two_levels
#check Trigger.many_squares
#check Trigger.square_lower
#check Trigger.column_budget
#check Trigger.harris_cube
#check Trigger.square_common
#check Trigger.square_contradiction
#check Trigger.pair_partition
#check Trigger.pair_concentration
#check Trigger.add_forbidden
#check Trigger.pair_triple
#check Trigger.pair_cubic
#check Trigger.scarce_tenth
#check Trigger.frankl_tenth

#print axioms Trigger.cell_mem
#print axioms Trigger.cell_pos
#print axioms Trigger.cl_insert
#print axioms Trigger.cl_mid
#print axioms Trigger.cell_mono
#print axioms Trigger.density_decr
#print axioms Trigger.fresh_product
#print axioms Trigger.twice_gain
#print axioms Trigger.cell_increase
#print axioms Trigger.local_density
#print axioms Trigger.density_sum
#print axioms Trigger.density_filter
#print axioms Trigger.reserve_upper
#print axioms Trigger.reserve_lower
#print axioms Trigger.reserve_le
#print axioms Trigger.cube_sides
#print axioms Trigger.pivot_gain
#print axioms Trigger.pivot_edges
#print axioms Trigger.pivot_swap
#print axioms Trigger.score_bits
#print axioms Trigger.score_edge
#print axioms Trigger.expand_score
#print axioms Trigger.pairLo_mono
#print axioms Trigger.pairHi_mono
#print axioms Trigger.pair_sorted
#print axioms Trigger.pair_sum
#print axioms Trigger.pair_diff
#print axioms Trigger.pair_contract
#print axioms Trigger.law_split
#print axioms Trigger.levelPair_lo
#print axioms Trigger.levelPair_hi
#print axioms Trigger.levelPair_nonneg
#print axioms Trigger.levelPair_support
#print axioms Trigger.levelPair_sum
#print axioms Trigger.jump_self
#print axioms Trigger.jump_levelPair
#print axioms Trigger.levelPair_form
#print axioms Trigger.levelPair_axes
#print axioms Trigger.smooth
#print axioms Trigger.layer_bound
#print axioms Trigger.jump_growing
#print axioms Trigger.jump_event
#print axioms Trigger.event_sum
#print axioms Trigger.jump_pivots
#print axioms Trigger.score_slice
#print axioms Trigger.jump_score
#print axioms Trigger.root_boundary
#print axioms Trigger.score_sum_zero
#print axioms Trigger.necessary
#print axioms Trigger.refine_closed
#print axioms Trigger.refine_tests
#print axioms Trigger.refine_cut
#print axioms Trigger.sufficient_from_decr
#print axioms Trigger.edge_estimate
#print axioms Trigger.weighted_rows
#print axioms Trigger.single_root_iff
#print axioms Trigger.edge_symm
#print axioms Trigger.edge_lower
#print axioms Trigger.edge_upper
#print axioms Trigger.edge_split
#print axioms Trigger.edge_subadd_step
#print axioms Trigger.edge_subadd
#print axioms Trigger.edge_mass
#print axioms Trigger.cube_edge
#print axioms Trigger.third_profile
#print axioms Trigger.root_profile
#print axioms Trigger.third_band
#print axioms Trigger.scaled_profile
#print axioms Trigger.force_card
#print axioms Trigger.force_top_closed
#print axioms Trigger.force_closed
#print axioms Trigger.force_stable
#print axioms Trigger.force_positive
#print axioms Trigger.force_outside
#print axioms Trigger.force_exclude
#print axioms Trigger.force_slice
#print axioms Trigger.force_tests
#print axioms Trigger.peel_point
#print axioms Trigger.slice_low
#print axioms Trigger.slice_high
#print axioms Trigger.slice_uc
#print axioms Trigger.slice_injective
#print axioms Trigger.slice_size
#print axioms Trigger.slice_mass
#print axioms Trigger.slice_data
#print axioms Trigger.scarce_column
#print axioms Trigger.mass_columns
#print axioms Trigger.total_scarce
#print axioms Trigger.down_edges
#print axioms Trigger.core_sub
#print axioms Trigger.sub_core
#print axioms Trigger.core_mono
#print axioms Trigger.core_mem
#print axioms Trigger.basin_eq
#print axioms Trigger.basin_data
#print axioms Trigger.basin_mono
#print axioms Trigger.basin_sum
#print axioms Trigger.small_up_mass
#print axioms Trigger.up_gap
#print axioms Trigger.basin_split
#print axioms Trigger.basin_card
#print axioms Trigger.basin_pos
#print axioms Trigger.cost_transfer
#print axioms Trigger.generator_bounds
#print axioms Trigger.clean_family
#print axioms Trigger.link_gap
#print axioms Trigger.block_size
#print axioms Trigger.block_empty
#print axioms Trigger.tail_four
#print axioms Trigger.tail_three
#print axioms Trigger.tail_two
#print axioms Trigger.thin_of_scarce
#print axioms Trigger.at_least_seven
#print axioms Trigger.scarce_density
#print axioms Trigger.frankl_density
#print axioms Trigger.pair_check
#print axioms Trigger.low_upper
#print axioms Trigger.square_low_card
#print axioms Trigger.low_order
#print axioms Trigger.rem_nonneg
#print axioms Trigger.rem_anti
#print axioms Trigger.rem_split
#print axioms Trigger.level_score
#print axioms Trigger.two_levels
#print axioms Trigger.shape_four
#print axioms Trigger.shape_large
#print axioms Trigger.shape_one
#print axioms Trigger.shape_tally
#print axioms Trigger.shape_cost
#print axioms Trigger.shape_eighth
#print axioms Trigger.shape_small
#print axioms Trigger.many_squares
#print axioms Trigger.slack_sum
#print axioms Trigger.square_lower
#print axioms Trigger.cross_union
#print axioms Trigger.column_budget
#print axioms Trigger.harris_sections
#print axioms Trigger.harris_cube
#print axioms Trigger.up_upper
#print axioms Trigger.square_cover_data
#print axioms Trigger.square_lost
#print axioms Trigger.square_partition
#print axioms Trigger.square_gap
#print axioms Trigger.square_dichotomy
#print axioms Trigger.square_all
#print axioms Trigger.square_insert
#print axioms Trigger.square_common
#print axioms Trigger.square_column_B
#print axioms Trigger.square_column_R
#print axioms Trigger.square_column_gap
#print axioms Trigger.square_contradiction
#print axioms Trigger.moving_sub
#print axioms Trigger.moving_mono
#print axioms Trigger.moving_singleton
#print axioms Trigger.moving_count
#print axioms Trigger.pair_disjoint
#print axioms Trigger.pair_upper
#print axioms Trigger.pair_partition
#print axioms Trigger.pair_gap
#print axioms Trigger.pair_concentration
#print axioms Trigger.add_upper
#print axioms Trigger.inside_upper
#print axioms Trigger.add_count
#print axioms Trigger.residue_mem
#print axioms Trigger.add_forbidden
#print axioms Trigger.add_inter
#print axioms Trigger.pair_triple
#print axioms Trigger.pair_missing
#print axioms Trigger.pair_root
#print axioms Trigger.pair_cubic
#print axioms Trigger.scarce_tenth
#print axioms Trigger.frankl_tenth
