import Main

#print Pinned.dim
#print Pinned.rk
#print Pinned.PinnedPair
#print Pinned.Profile
#print Pinned.Region
#print Pinned.Compatible
#print Pinned.Gauge
#print Pinned.ExactProfile
#print Pinned.Agrees
#print Pinned.Spectrum
#print Pinned.Capacity
#print Pinned.bracket
#print Pinned.block
#print Pinned.output
#print Pinned.stack
#print Pinned.row
#print Pinned.firstFactor
#print Pinned.lastFactor
#print Pinned.Completed
#print Pinned.Fiber
#print Pinned.inner
#print Pinned.leftRank
#print Pinned.topRank
#print Pinned.Boundary
#print Pinned.slack
#print Pinned.Same
#print Pinned.Ranks
#print Pinned.Fixed
#print Pinned.limitRank
#print Pinned.Upper
#print Pinned.Strict
#print Pinned.Diag
#print Pinned.Separate
#print Pinned.Solves
#print Pinned.Onto
#print Pinned.position
#print Pinned.gap
#print Pinned.interior
#print Pinned.rest
#print Pinned.Reads
#print Pinned.FreeAt
#print Pinned.Follows
#print Pinned.completion
#print Pinned.Edges
#print Pinned.Solutions
#print Pinned.readFree
#print Pinned.assign
#print Pinned.BoundedHeight
#print Pinned.Many
#print Pinned.collect
#print Pinned.combine
#print Pinned.columns
#print Pinned.rows
#print Pinned.pureCorner
#print Pinned.Exterior
#print Pinned.AvoidZero

#check Pinned.pinned_profile
#check Pinned.rank_spectrum
#check Pinned.gauge_iff
#check Pinned.singular_profile
#check Pinned.full_spectrum
#check Pinned.minimum_ranks
#check Pinned.product_test
#check Pinned.block_product
#check Pinned.fiber_pinned
#check Pinned.commutator_image
#check Pinned.commutator_spectrum
#check Pinned.commutator_orbits
#check Pinned.same_orbit
#check Pinned.transverse_image
#check Pinned.resize
#check Pinned.attainable_rank
#check Pinned.repair_test
#check Pinned.collision
#check Pinned.onto_separate
#check Pinned.fill_free
#check Pinned.determined
#check Pinned.onto_iff
#check Pinned.free_bijection
#check Pinned.solution_count
#check Pinned.palette
#check Pinned.field_threshold
#check Pinned.many_product
#check Pinned.many_test
#check Pinned.many_transverse
#check Pinned.repeated
#check Pinned.pure_image
#check Pinned.zero_middle
#check Pinned.pure_width
#check Pinned.width_family
#check Pinned.exterior_image
#check Pinned.pure_obstruction

#print axioms Pinned.zero_on
#print axioms Pinned.split_section
#print axioms Pinned.pseudo_inverse
#print axioms Pinned.project_away
#print axioms Pinned.nullity
#print axioms Pinned.rank_image
#print axioms Pinned.rank_product
#print axioms Pinned.dim_le
#print axioms Pinned.dim_lt
#print axioms Pinned.sylvester
#print axioms Pinned.disjoint_max
#print axioms Pinned.rank_bump
#print axioms Pinned.best_rank
#print axioms Pinned.seed_left
#print axioms Pinned.exact_left
#print axioms Pinned.seed_right
#print axioms Pinned.exact_right
#print axioms Pinned.profile_necessary
#print axioms Pinned.profile_sufficient
#print axioms Pinned.pinned_profile
#print axioms Pinned.fill
#print axioms Pinned.dim_sup
#print axioms Pinned.dim_top
#print axioms Pinned.dim_bot
#print axioms Pinned.dim_bound
#print axioms Pinned.injective_rank
#print axioms Pinned.surjective_rank
#print axioms Pinned.least_image
#print axioms Pinned.kernel_options
#print axioms Pinned.image_options
#print axioms Pinned.rank_spectrum
#print axioms Pinned.pinned_exists
#print axioms Pinned.gauge_equal
#print axioms Pinned.factor_equivalence
#print axioms Pinned.gauge_iff
#print axioms Pinned.corner_eq
#print axioms Pinned.singular_seed
#print axioms Pinned.exact_necessary
#print axioms Pinned.singular_sufficient
#print axioms Pinned.singular_profile
#print axioms Pinned.meet_fiber
#print axioms Pinned.join_fiber
#print axioms Pinned.projection_rank
#print axioms Pinned.singular_kernel
#print axioms Pinned.singular_image
#print axioms Pinned.agrees_of_pinned
#print axioms Pinned.full_spectrum
#print axioms Pinned.minimum_ranks
#print axioms Pinned.product_test
#print axioms Pinned.scalar_shift
#print axioms Pinned.block_apply
#print axioms Pinned.output_apply
#print axioms Pinned.output_inj
#print axioms Pinned.corner_product
#print axioms Pinned.block_product
#print axioms Pinned.first_pin
#print axioms Pinned.last_pin
#print axioms Pinned.first_free
#print axioms Pinned.last_free
#print axioms Pinned.fiber_pinned
#print axioms Pinned.completed_fiber
#print axioms Pinned.boundary_agrees
#print axioms Pinned.slack_exact
#print axioms Pinned.commutator_image
#print axioms Pinned.commutator_spectrum
#print axioms Pinned.commutator_orbits
#print axioms Pinned.same_orbit
#print axioms Pinned.transverse_image
#print axioms Pinned.same_trans
#print axioms Pinned.same_ranks
#print axioms Pinned.add_rank
#print axioms Pinned.rank_diff
#print axioms Pinned.diff_triangle
#print axioms Pinned.diff_one
#print axioms Pinned.meets_rank
#print axioms Pinned.lower_rank
#print axioms Pinned.ranks_necessary
#print axioms Pinned.raise_rank
#print axioms Pinned.same_self
#print axioms Pinned.resize
#print axioms Pinned.fixed_image
#print axioms Pinned.fixed_limit
#print axioms Pinned.attainable_rank
#print axioms Pinned.repair_test
#print axioms Pinned.on_edge
#print axioms Pinned.mul_off
#print axioms Pinned.mul_diag
#print axioms Pinned.strict_comm
#print axioms Pinned.bracket_matrix
#print axioms Pinned.diagonal_action
#print axioms Pinned.maximal_nonzero
#print axioms Pinned.triangular_inverse
#print axioms Pinned.stack_injective
#print axioms Pinned.row_surjective
#print axioms Pinned.support_below
#print axioms Pinned.lift_last
#print axioms Pinned.collision
#print axioms Pinned.matrix_shift
#print axioms Pinned.shift_diag
#print axioms Pinned.onto_separate
#print axioms Pinned.position_strict
#print axioms Pinned.gap_pos
#print axioms Pinned.gaps
#print axioms Pinned.product_entry
#print axioms Pinned.comm_entry
#print axioms Pinned.rest_eq
#print axioms Pinned.scalar_solve
#print axioms Pinned.scalar_unique
#print axioms Pinned.step_free
#print axioms Pinned.gap_bound
#print axioms Pinned.fill_free
#print axioms Pinned.determined
#print axioms Pinned.onto_iff
#print axioms Pinned.free_bijection
#print axioms Pinned.solution_count
#print axioms Pinned.level_labels
#print axioms Pinned.palette
#print axioms Pinned.field_threshold
#print axioms Pinned.combine_eval
#print axioms Pinned.combine_single
#print axioms Pinned.collect_product
#print axioms Pinned.combine_all
#print axioms Pinned.many_product
#print axioms Pinned.many_test
#print axioms Pinned.many_transverse
#print axioms Pinned.repeated
#print axioms Pinned.pure_left
#print axioms Pinned.pure_top
#print axioms Pinned.pure_ranks
#print axioms Pinned.pure_rank
#print axioms Pinned.pure_image
#print axioms Pinned.zero_middle
#print axioms Pinned.pure_width
#print axioms Pinned.width_family
#print axioms Pinned.exterior_image
#print axioms Pinned.pure_obstruction
