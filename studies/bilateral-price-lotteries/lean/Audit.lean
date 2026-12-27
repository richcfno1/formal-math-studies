import Main

/-! Core definitions, statements and axiom dependencies. -/

#print Trade.Grid
#print Trade.accepted
#print Trade.probability
#print Trade.Cap
#print Trade.miss
#print Trade.Cuts
#print Trade.step
#print Trade.Walk
#print Trade.reach
#print Trade.greatest
#print Trade.Design
#print Trade.Two
#print Trade.Three
#print Trade.Light
#print Trade.pair
#print Trade.triple
#print Trade.tripleAt
#print Trade.tests
#print Trade.value
#print Trade.evenGrid
#print Trade.seedValue
#print Trade.level
#print Trade.angle
#print Trade.halfStep
#print Trade.barrier
#print Trade.scale
#print Trade.target
#print Trade.angular
#print Trade.index
#print Trade.Segment
#print Trade.part
#print Trade.refineLaw
#print Trade.budgets
#print Trade.best
#print Trade.Plan
#print Trade.closedPlans
#print Trade.box
#print Trade.pad
#print Trade.span
#print Trade.Claim
#print Trade.Pack
#print Trade.Short
#print Trade.AllPacks
#print Trade.Gaps
#print Trade.Reweight
#print Trade.asks
#print Trade.requiredMass
#print Trade.Example.loc
#print Trade.Example.prices
#print Trade.Example.bound
#print Trade.Small.poly
#print Trade.Small.heavy
#print Trade.Small.light
#print Trade.Small.Root
#print Trade.Small.Constants
#print Trade.Small.Ends
#print Trade.Small.pattern
#print Trade.Small.three

#check Trade.Grid.nonneg
#check Trade.Grid.le_one
#check Trade.Grid.pos
#check Trade.Grid.bounds
#check Trade.mass
#check Trade.Cap.nonneg
#check Trade.Cap.cuts
#check Trade.bracket
#check Trade.Cuts.cap
#check Trade.cap_iff
#check Trade.Cuts.strict
#check Trade.le_step
#check Trade.step_le
#check Trade.step_lb
#check Trade.step_mul
#check Trade.step_mono
#check Trade.routes
#check Trade.Walk.nonneg
#check Trade.Cuts.walk
#check Trade.reach_le
#check Trade.reach_mono
#check Trade.reach_add
#check Trade.Cuts.greatest
#check Trade.build
#check Trade.path_test
#check Trade.step_eq
#check Trade.two_iff
#check Trade.design_iff
#check Trade.step_tangent
#check Trade.light_three
#check Trade.light_design
#check Trade.pair_le
#check Trade.triple_iff
#check Trade.triple_le
#check Trade.tests_nonempty
#check Trade.value_iff
#check Trade.optimum
#check Trade.even_grid
#check Trade.atom
#check Trade.center_max
#check Trade.seed_cap
#check Trade.price_interval
#check Trade.seed_lower
#check Trade.seed_optimal
#check Trade.middle_price
#check Trade.angle_mono
#check Trade.angle_zero
#check Trade.angle_one
#check Trade.scale_pos
#check Trade.sin_identity
#check Trade.angle_step
#check Trade.angle_tight
#check Trade.half_bounds
#check Trade.half_tan_pos
#check Trade.half_atan
#check Trade.half_eq
#check Trade.angular_sum
#check Trade.angular_lower
#check Trade.price_barrier
#check Trade.target_zero
#check Trade.target_end
#check Trade.target_mono
#check Trade.target_diff
#check Trade.angle_target
#check Trade.angular_grid
#check Trade.angular_two
#check Trade.angular_stability
#check Trade.unique_two
#check Trade.barrier_bounds
#check Trade.barrier_small
#check Trade.forced_boundary
#check Trade.strict_barrier
#check Trade.index_zero
#check Trade.index_end
#check Trade.index_strict
#check Trade.index_step
#check Trade.index_cover
#check Trade.part_left
#check Trade.part_right
#check Trade.segment_match
#check Trade.refine_eq
#check Trade.refine_anchor
#check Trade.refine_step
#check Trade.refine_grid
#check Trade.refine_two
#check Trade.refine_design
#check Trade.grid_closed
#check Trade.box_compact
#check Trade.pad_grid
#check Trade.into_box
#check Trade.seeds_member
#check Trade.minimum
#check Trade.joint_barrier
#check Trade.joint_strict
#check Trade.joint_upper
#check Trade.vanishing_step
#check Trade.shifted_barrier
#check Trade.best_limit
#check Trade.seed_sandwich
#check Trade.seed_limit
#check Trade.claim_of_large
#check Trade.Claim.force
#check Trade.Pack.le
#check Trade.Reweight.test
#check Trade.zero_ask
#check Trade.AllPacks.bdd
#check Trade.AllPacks.le
#check Trade.AllPacks.grid
#check Trade.AllPacks.constraint
#check Trade.AllPacks.cap
#check Trade.reweight_iff
#check Trade.least_mass
#check Trade.Claim.tangent
#check Trade.Pack.linear
#check Trade.Claim.residual
#check Trade.claim_pair
#check Trade.pivot
#check Trade.six
#check Trade.five_suffice
#check Trade.five_test
#check Trade.Example.location_table
#check Trade.Example.demand_table
#check Trade.Example.grid
#check Trade.Example.gaps
#check Trade.Example.pack_bound
#check Trade.Example.four
#check Trade.Example.need_five
#check Trade.Small.root_exists
#check Trade.Small.Root.constants
#check Trade.Small.necessary
#check Trade.Small.Ends.props
#check Trade.Small.classification
#check Trade.Small.realize
#check Trade.Small.quartic
#check Trade.Small.optimum_root
#check Trade.Small.asymmetric
#check Trade.fixed_probabilities
#check Trade.fixed_prices
#check Trade.five_sharp
#check Trade.low_counts
#check Trade.three_lotteries
#check Trade.menu_comparison
#check Trade.rates

#print axioms Trade.Grid.nonneg
#print axioms Trade.Grid.le_one
#print axioms Trade.Grid.pos
#print axioms Trade.Grid.bounds
#print axioms Trade.mass
#print axioms Trade.Cap.nonneg
#print axioms Trade.Cap.cuts
#print axioms Trade.bracket
#print axioms Trade.Cuts.cap
#print axioms Trade.cap_iff
#print axioms Trade.Cuts.strict
#print axioms Trade.le_step
#print axioms Trade.step_le
#print axioms Trade.step_lb
#print axioms Trade.step_mul
#print axioms Trade.step_mono
#print axioms Trade.routes
#print axioms Trade.Walk.nonneg
#print axioms Trade.Cuts.walk
#print axioms Trade.reach_le
#print axioms Trade.reach_mono
#print axioms Trade.reach_add
#print axioms Trade.Cuts.greatest
#print axioms Trade.build
#print axioms Trade.path_test
#print axioms Trade.step_eq
#print axioms Trade.two_iff
#print axioms Trade.design_iff
#print axioms Trade.step_tangent
#print axioms Trade.light_three
#print axioms Trade.light_design
#print axioms Trade.pair_le
#print axioms Trade.triple_iff
#print axioms Trade.triple_le
#print axioms Trade.tests_nonempty
#print axioms Trade.value_iff
#print axioms Trade.optimum
#print axioms Trade.even_grid
#print axioms Trade.atom
#print axioms Trade.center_max
#print axioms Trade.seed_cap
#print axioms Trade.price_interval
#print axioms Trade.seed_lower
#print axioms Trade.seed_optimal
#print axioms Trade.middle_price
#print axioms Trade.angle_mono
#print axioms Trade.angle_zero
#print axioms Trade.angle_one
#print axioms Trade.scale_pos
#print axioms Trade.sin_identity
#print axioms Trade.angle_step
#print axioms Trade.angle_tight
#print axioms Trade.half_bounds
#print axioms Trade.half_tan_pos
#print axioms Trade.half_atan
#print axioms Trade.half_eq
#print axioms Trade.angular_sum
#print axioms Trade.angular_lower
#print axioms Trade.price_barrier
#print axioms Trade.target_zero
#print axioms Trade.target_end
#print axioms Trade.target_mono
#print axioms Trade.target_diff
#print axioms Trade.angle_target
#print axioms Trade.angular_grid
#print axioms Trade.angular_two
#print axioms Trade.angular_stability
#print axioms Trade.unique_two
#print axioms Trade.barrier_bounds
#print axioms Trade.barrier_small
#print axioms Trade.forced_boundary
#print axioms Trade.strict_barrier
#print axioms Trade.index_zero
#print axioms Trade.index_end
#print axioms Trade.index_strict
#print axioms Trade.index_step
#print axioms Trade.index_cover
#print axioms Trade.part_left
#print axioms Trade.part_right
#print axioms Trade.segment_match
#print axioms Trade.refine_eq
#print axioms Trade.refine_anchor
#print axioms Trade.refine_step
#print axioms Trade.refine_grid
#print axioms Trade.refine_two
#print axioms Trade.refine_design
#print axioms Trade.grid_closed
#print axioms Trade.box_compact
#print axioms Trade.pad_grid
#print axioms Trade.into_box
#print axioms Trade.seeds_member
#print axioms Trade.minimum
#print axioms Trade.joint_barrier
#print axioms Trade.joint_strict
#print axioms Trade.joint_upper
#print axioms Trade.vanishing_step
#print axioms Trade.shifted_barrier
#print axioms Trade.best_limit
#print axioms Trade.seed_sandwich
#print axioms Trade.seed_limit
#print axioms Trade.claim_of_large
#print axioms Trade.Claim.force
#print axioms Trade.Pack.le
#print axioms Trade.Reweight.test
#print axioms Trade.zero_ask
#print axioms Trade.AllPacks.bdd
#print axioms Trade.AllPacks.le
#print axioms Trade.AllPacks.grid
#print axioms Trade.AllPacks.constraint
#print axioms Trade.AllPacks.cap
#print axioms Trade.reweight_iff
#print axioms Trade.least_mass
#print axioms Trade.Claim.tangent
#print axioms Trade.Pack.linear
#print axioms Trade.Claim.residual
#print axioms Trade.claim_pair
#print axioms Trade.pivot
#print axioms Trade.six
#print axioms Trade.five_suffice
#print axioms Trade.five_test
#print axioms Trade.Example.location_table
#print axioms Trade.Example.demand_table
#print axioms Trade.Example.grid
#print axioms Trade.Example.gaps
#print axioms Trade.Example.pack_bound
#print axioms Trade.Example.four
#print axioms Trade.Example.need_five
#print axioms Trade.Small.root_exists
#print axioms Trade.Small.Root.constants
#print axioms Trade.Small.necessary
#print axioms Trade.Small.Ends.props
#print axioms Trade.Small.classification
#print axioms Trade.Small.realize
#print axioms Trade.Small.quartic
#print axioms Trade.Small.optimum_root
#print axioms Trade.Small.asymmetric
#print axioms Trade.fixed_probabilities
#print axioms Trade.fixed_prices
#print axioms Trade.five_sharp
#print axioms Trade.low_counts
#print axioms Trade.three_lotteries
#print axioms Trade.menu_comparison
#print axioms Trade.rates
