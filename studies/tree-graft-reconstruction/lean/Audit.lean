import Main

/-! Mathematical definitions, principal statements and dependencies. -/

#print Graft.Tree
#print Graft.Bud
#print Graft.Profile
#print Graft.reach
#print Graft.gap
#print Graft.fits
#print Graft.allowed
#print Graft.dominates
#print Graft.slack
#print Graft.active
#print Graft.optimal
#print Graft.apex
#print Graft.loss
#print Graft.drift
#print Graft.reachLimit
#print Graft.pairLimit
#print Graft.along
#print Graft.candidate
#print Graft.table
#print Graft.combine
#print Graft.Instance
#print Graft.separated
#print Graft.conditions
#print Graft.greatest
#print Graft.Cell
#print Graft.meets
#print Graft.supports
#print Graft.Weights
#print Graft.relaxed
#print Graft.priced
#print Graft.initial
#print Graft.optionPrice
#print Graft.demandPrice
#print Graft.Ticket
#print Graft.score
#print Graft.price
#print Graft.footprint
#print Graft.Budget
#print Graft.allowance
#print Graft.Route
#print Graft.costs
#print Graft.shortest
#print Graft.options
#print Graft.allOptions
#print Graft.near
#print Graft.pathTest
#print Graft.metricTest
#print Graft.tighten
#print Graft.place
#print Graft.soften
#print Graft.affordable
#print Graft.routeScore
#print Graft.Entry
#print Graft.listing
#print Graft.quoteRoute
#print Graft.roadPrice
#print Graft.line
#print Graft.tip
#print Graft.corridor
#print Graft.uniform
#print Graft.Mark
#print Graft.rescue
#print Graft.Node
#print Graft.fixedSites
#print Graft.linked
#print Graft.lineBudget
#print Graft.fee
#print Graft.critical
#print Graft.whole
#print Graft.ramp
#print Graft.splitAt
#print Graft.atSite
#print Graft.positioned
#print Graft.prescribed
#print Graft.consistent
#print Graft.inside
#print Graft.outward
#print Graft.spans
#print Graft.ball

#check Graft.cone_iff
#check Graft.one_feasible
#check Graft.lipschitz
#check Graft.finite_loss
#check Graft.pair_test
#check Graft.local_attainment
#check Graft.extension_bound
#check Graft.table_four
#check Graft.separation_iff
#check Graft.five_cells
#check Graft.minimax
#check Graft.exact_subsystem
#check Graft.five_sharp
#check Graft.corridor_price
#check Graft.upper_closure
#check Graft.upper_iff
#check Graft.route_reduction
#check Graft.upper_minimax
#check Graft.chain_price
#check Graft.chain_fails
#check Graft.any_cut
#check Graft.extend_positions
#check Graft.marginal
#check Graft.mixed_iff
#check Graft.mixed_tips

#print axioms Graft.on_path
#print axioms Graft.reach_mono
#print axioms Graft.gap_symm
#print axioms Graft.gap_mono
#print axioms Graft.dominates_antisymm
#print axioms Graft.slack_bound
#print axioms Graft.contact
#print axioms Graft.height_at_contact
#print axioms Graft.cone
#print axioms Graft.unique
#print axioms Graft.realize_pair
#print axioms Graft.exists_optimal
#print axioms Graft.apex_optimal
#print axioms Graft.cone_iff
#print axioms Graft.apex_nonneg
#print axioms Graft.one_feasible
#print axioms Graft.shifted_cone
#print axioms Graft.lipschitz
#print axioms Graft.gap_change
#print axioms Graft.exact_cone_loss
#print axioms Graft.loss_iff
#print axioms Graft.finite_loss
#print axioms Graft.reach_bound
#print axioms Graft.reach_exact
#print axioms Graft.pair_bound
#print axioms Graft.pair_exact
#print axioms Graft.reach_test
#print axioms Graft.pair_test
#print axioms Graft.local_attainment
#print axioms Graft.as_bud
#print axioms Graft.extension_bound
#print axioms Graft.extension_nonneg
#print axioms Graft.table_symm
#print axioms Graft.table_diag
#print axioms Graft.table_nonneg
#print axioms Graft.table_triangle
#print axioms Graft.table_four
#print axioms Graft.back_table
#print axioms Graft.leaf_table
#print axioms Graft.joint_table
#print axioms Graft.necessary
#print axioms Graft.reconstruct
#print axioms Graft.separation_iff
#print axioms Graft.greatest_iff
#print axioms Graft.covers_extensions
#print axioms Graft.supports_of_separated
#print axioms Graft.two_suffice
#print axioms Graft.two_reach
#print axioms Graft.four_suffice
#print axioms Graft.five_cells
#print axioms Graft.initial_iff
#print axioms Graft.option_iff
#print axioms Graft.demand_iff
#print axioms Graft.score_test
#print axioms Graft.price_iff
#print axioms Graft.minimax
#print axioms Graft.footprint_size
#print axioms Graft.footprint_score
#print axioms Graft.exact_subsystem
#print axioms Graft.route_nonneg
#print axioms Graft.reverse_route
#print axioms Graft.direct_mem
#print axioms Graft.costs_exist
#print axioms Graft.shortest_symm
#print axioms Graft.costs_nonneg
#print axioms Graft.shortest_nonneg
#print axioms Graft.shortest_le
#print axioms Graft.shortest_direct
#print axioms Graft.shortest_self
#print axioms Graft.shortest_triangle
#print axioms Graft.extend
#print axioms Graft.insert_via
#print axioms Graft.step_cases
#print axioms Graft.options_sound
#print axioms Graft.option_nonneg
#print axioms Graft.stay_available
#print axioms Graft.direct_available
#print axioms Graft.add_both
#print axioms Graft.add_before
#print axioms Graft.add_after
#print axioms Graft.bypass
#print axioms Graft.route_reduction
#print axioms Graft.travel
#print axioms Graft.path_necessary
#print axioms Graft.use_shortest
#print axioms Graft.tightened_ok
#print axioms Graft.tightened_diff
#print axioms Graft.placement
#print axioms Graft.upper_iff
#print axioms Graft.upper_closure
#print axioms Graft.mem_listing
#print axioms Graft.listing_nonempty
#print axioms Graft.score_path
#print axioms Graft.price_condition
#print axioms Graft.upper_minimax
#print axioms Graft.corridor_threshold
#print axioms Graft.corridor_price
#print axioms Graft.rescue_meets
#print axioms Graft.five_sharp
#print axioms Graft.loss_sharp
#print axioms Graft.full_path
#print axioms Graft.chain_bound
#print axioms Graft.ramp_range
#print axioms Graft.chain_solution
#print axioms Graft.chain_price
#print axioms Graft.chain_fails
#print axioms Graft.any_cut
#print axioms Graft.positioned_shortest
#print axioms Graft.restriction
#print axioms Graft.prescribed_test
#print axioms Graft.extend_positions
#print axioms Graft.marginal
#print axioms Graft.outward_le
#print axioms Graft.reaches_outward
#print axioms Graft.tip_iff
#print axioms Graft.trim
#print axioms Graft.clip
#print axioms Graft.pair_extension
#print axioms Graft.mixed_iff
#print axioms Graft.mixed_tips
