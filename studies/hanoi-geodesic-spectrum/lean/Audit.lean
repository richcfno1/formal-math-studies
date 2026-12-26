import Main

#print DiskMetric.Peg
#print DiskMetric.third
#print DiskMetric.State
#print DiskMetric.stateFintype
#print DiskMetric.tower
#print DiskMetric.Positive
#print DiskMetric.cap
#print DiskMetric.digit
#print DiskMetric.corner
#print DiskMetric.direct
#print DiskMetric.via
#print DiskMetric.Move
#print DiskMetric.Walk
#print DiskMetric.Optimal
#print DiskMetric.Series
#print DiskMetric.atom
#print DiskMetric.layer
#print DiskMetric.stack
#print DiskMetric.digits
#print DiskMetric.score
#print DiskMetric.average
#print DiskMetric.mass
#print DiskMetric.ties
#print DiskMetric.visible
#print DiskMetric.Rising
#print DiskMetric.SplitAt
#print DiskMetric.restore
#print DiskMetric.sameTests
#print DiskMetric.scan
#print DiskMetric.samples
#print DiskMetric.prices
#print DiskMetric.decode
#print DiskMetric.doubleOptimal
#print DiskMetric.observations

#check DiskMetric.third_swap
#check DiskMetric.third_left
#check DiskMetric.third_right
#check DiskMetric.move_symm
#check DiskMetric.single
#check DiskMetric.concat
#check DiskMetric.reverse_walk
#check DiskMetric.lift_walk
#check DiskMetric.switch
#check DiskMetric.project_walk
#check DiskMetric.first_exit
#check DiskMetric.tower_corner
#check DiskMetric.top_lipschitz
#check DiskMetric.move_bound
#check DiskMetric.corner_lower
#check DiskMetric.to_corner_lower
#check DiskMetric.from_corner_lower
#check DiskMetric.to_corner
#check DiskMetric.corner_optimal
#check DiskMetric.direct_walk
#check DiskMetric.via_walk
#check DiskMetric.early_direct
#check DiskMetric.late_direct
#check DiskMetric.middle_via
#check DiskMetric.path_bound
#check DiskMetric.distance_bound
#check DiskMetric.shortest_cost
#check DiskMetric.optimal_iff
#check DiskMetric.tie_iff
#check DiskMetric.common_peg
#check DiskMetric.two_disc_tie
#check DiskMetric.zero_cost_exception
#check DiskMetric.sum_three
#check DiskMetric.score_left
#check DiskMetric.score_right
#check DiskMetric.score_mid
#check DiskMetric.average_eq
#check DiskMetric.commute
#check DiskMetric.stack_layer
#check DiskMetric.mass_step
#check DiskMetric.mass_append
#check DiskMetric.spectrum
#check DiskMetric.reversed
#check DiskMetric.negative
#check DiskMetric.before_head
#check DiskMetric.before_all
#check DiskMetric.initial
#check DiskMetric.onset
#check DiskMetric.cutoff
#check DiskMetric.layer_split
#check DiskMetric.early
#check DiskMetric.swap_split
#check DiskMetric.separate
#check DiskMetric.first_disagreement
#check DiskMetric.visible_iff
#check DiskMetric.weights
#check DiskMetric.capacity_sum
#check DiskMetric.capacity_bound
#check DiskMetric.ordered
#check DiskMetric.digits_injective
#check DiskMetric.restore_exact
#check DiskMetric.distinguish
#check DiskMetric.recovery
#check DiskMetric.jump
#check DiskMetric.increment
#check DiskMetric.scan_exact
#check DiskMetric.prices_digits
#check DiskMetric.decoder_exact
#check DiskMetric.capacity_probe
#check DiskMetric.past_capacity
#check DiskMetric.highest
#check DiskMetric.full_inverse
#check DiskMetric.collision
#check DiskMetric.threshold
#check DiskMetric.observed_count
#check DiskMetric.inverse_observations
#check DiskMetric.all_seen
#check DiskMetric.tail_equal
#check DiskMetric.known_length
#check DiskMetric.fixed_collision
#check DiskMetric.fixed_threshold

#print axioms DiskMetric.Peg
#print axioms DiskMetric.third
#print axioms DiskMetric.State
#print axioms DiskMetric.stateFintype
#print axioms DiskMetric.tower
#print axioms DiskMetric.Positive
#print axioms DiskMetric.cap
#print axioms DiskMetric.digit
#print axioms DiskMetric.corner
#print axioms DiskMetric.direct
#print axioms DiskMetric.via
#print axioms DiskMetric.Move
#print axioms DiskMetric.Walk
#print axioms DiskMetric.Optimal
#print axioms DiskMetric.third_swap
#print axioms DiskMetric.third_left
#print axioms DiskMetric.third_right
#print axioms DiskMetric.move_symm
#print axioms DiskMetric.single
#print axioms DiskMetric.concat
#print axioms DiskMetric.reverse_walk
#print axioms DiskMetric.lift_walk
#print axioms DiskMetric.switch
#print axioms DiskMetric.project_walk
#print axioms DiskMetric.first_exit
#print axioms DiskMetric.tower_corner
#print axioms DiskMetric.top_lipschitz
#print axioms DiskMetric.move_bound
#print axioms DiskMetric.corner_lower
#print axioms DiskMetric.to_corner_lower
#print axioms DiskMetric.from_corner_lower
#print axioms DiskMetric.to_corner
#print axioms DiskMetric.corner_optimal
#print axioms DiskMetric.direct_walk
#print axioms DiskMetric.via_walk
#print axioms DiskMetric.early_direct
#print axioms DiskMetric.late_direct
#print axioms DiskMetric.middle_via
#print axioms DiskMetric.path_bound
#print axioms DiskMetric.distance_bound
#print axioms DiskMetric.shortest_cost
#print axioms DiskMetric.optimal_iff
#print axioms DiskMetric.tie_iff
#print axioms DiskMetric.common_peg
#print axioms DiskMetric.two_disc_tie
#print axioms DiskMetric.zero_cost_exception
#print axioms DiskMetric.Series
#print axioms DiskMetric.atom
#print axioms DiskMetric.layer
#print axioms DiskMetric.stack
#print axioms DiskMetric.digits
#print axioms DiskMetric.score
#print axioms DiskMetric.average
#print axioms DiskMetric.sum_three
#print axioms DiskMetric.score_left
#print axioms DiskMetric.score_right
#print axioms DiskMetric.score_mid
#print axioms DiskMetric.average_eq
#print axioms DiskMetric.mass
#print axioms DiskMetric.ties
#print axioms DiskMetric.commute
#print axioms DiskMetric.stack_layer
#print axioms DiskMetric.mass_step
#print axioms DiskMetric.mass_append
#print axioms DiskMetric.spectrum
#print axioms DiskMetric.visible
#print axioms DiskMetric.Rising
#print axioms DiskMetric.SplitAt
#print axioms DiskMetric.reversed
#print axioms DiskMetric.negative
#print axioms DiskMetric.before_head
#print axioms DiskMetric.before_all
#print axioms DiskMetric.initial
#print axioms DiskMetric.onset
#print axioms DiskMetric.cutoff
#print axioms DiskMetric.layer_split
#print axioms DiskMetric.early
#print axioms DiskMetric.swap_split
#print axioms DiskMetric.separate
#print axioms DiskMetric.first_disagreement
#print axioms DiskMetric.visible_iff
#print axioms DiskMetric.weights
#print axioms DiskMetric.capacity_sum
#print axioms DiskMetric.capacity_bound
#print axioms DiskMetric.ordered
#print axioms DiskMetric.digits_injective
#print axioms DiskMetric.restore
#print axioms DiskMetric.restore_exact
#print axioms DiskMetric.sameTests
#print axioms DiskMetric.distinguish
#print axioms DiskMetric.recovery
#print axioms DiskMetric.scan
#print axioms DiskMetric.samples
#print axioms DiskMetric.prices
#print axioms DiskMetric.decode
#print axioms DiskMetric.jump
#print axioms DiskMetric.increment
#print axioms DiskMetric.scan_exact
#print axioms DiskMetric.prices_digits
#print axioms DiskMetric.decoder_exact
#print axioms DiskMetric.capacity_probe
#print axioms DiskMetric.past_capacity
#print axioms DiskMetric.highest
#print axioms DiskMetric.full_inverse
#print axioms DiskMetric.collision
#print axioms DiskMetric.threshold
#print axioms DiskMetric.doubleOptimal
#print axioms DiskMetric.observations
#print axioms DiskMetric.observed_count
#print axioms DiskMetric.inverse_observations
#print axioms DiskMetric.all_seen
#print axioms DiskMetric.tail_equal
#print axioms DiskMetric.known_length
#print axioms DiskMetric.fixed_collision
#print axioms DiskMetric.fixed_threshold
