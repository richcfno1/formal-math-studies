import Main

/-! Inspect the model, public claims and dependencies of every proof. -/

#print Layer.sq
#print Layer.value
#print Layer.Good
#print Layer.Feasible
#print Layer.profiles
#print Layer.grow
#print Layer.Best
#print Layer.cut
#print Layer.Pair
#print Layer.phase
#print Layer.poly
#print Layer.Global
#print Layer.Minimal
#print Layer.s
#print Layer.potential
#print Layer.baseline
#print Layer.reverseSlope
#print Layer.ratio
#print Layer.strainRev
#print Layer.strain
#print Layer.deviation
#print Layer.damage
#print Layer.reverseValue
#print Layer.volume
#print Layer.response
#print Layer.Digraph
#print Layer.Apart
#print Layer.starKernel
#print Layer.bend
#print Layer.shift
#print Layer.merge
#print Layer.leaves
#print Layer.starScore
#print Layer.curvature
#print Layer.slope
#print Layer.Carries
#print Layer.Complete
#print Layer.pairStar
#print Layer.inversion
#print Layer.charge
#print Layer.charges
#print Layer.orderGraph
#print Layer.fall2
#print Layer.fall3
#print Layer.samePairs
#print Layer.raw
#print Layer.density
#print Layer.toss
#print Layer.tilt
#print Layer.crossPairs
#print Layer.scaled
#print Layer.Wins
#print Layer.Enough

#check Layer.best_exists
#check Layer.split_value
#check Layer.local_pair
#check Layer.gap_bound
#check Layer.first_ratio
#check Layer.unique_phase
#check Layer.three_forces
#check Layer.two_exists
#check Layer.triple_improves
#check Layer.two_transition
#check Layer.optimal_ratio
#check Layer.support_bound
#check Layer.finite_search
#check Layer.finite_optimum
#check Layer.contraction
#check Layer.step_potential
#check Layer.cumulative
#check Layer.layer_asymptotic
#check Layer.count_estimate
#check Layer.base_defect
#check Layer.strain_nn
#check Layer.reverse_deviation
#check Layer.geometric_lower
#check Layer.zero_unattained
#check Layer.upper_stability
#check Layer.quadratic_upper
#check Layer.quadratic_lower
#check Layer.value_expansion
#check Layer.optimizer_stability
#check Layer.bend_eq
#check Layer.merge_identity
#check Layer.tournament_cost
#check Layer.oriented_reduction
#check Layer.oriented_defect
#check Layer.oriented_twins
#check Layer.tournament_order
#check Layer.oriented_realizes
#check Layer.oriented_cap
#check Layer.tilted_round
#check Layer.discrete_lower
#check Layer.discrete_identity
#check Layer.discrete_upper
#check Layer.order_wins
#check Layer.host_budget
#check Layer.host_transition
#check Layer.least_host_law
#check Layer.density_bounds

-- Profiles
#print axioms Layer.mass_nn
#print axioms Layer.sq_append
#print axioms Layer.value_append
#print axioms Layer.profiles_compact
#print axioms Layer.prune
#print axioms Layer.embed_profile
#print axioms Layer.best_exists

-- Variation
#print axioms Layer.split_value
#print axioms Layer.exchange
#print axioms Layer.local_pair
#print axioms Layer.ordered
#print axioms Layer.gap_bound
#print axioms Layer.stationary_polynomial
#print axioms Layer.step_bound

-- Transition
#print axioms Layer.compare_poly
#print axioms Layer.sign_phase
#print axioms Layer.first_ratio
#print axioms Layer.three_forces
#print axioms Layer.phase_bound
#print axioms Layer.unique_phase
#print axioms Layer.needs_two
#print axioms Layer.two_exists
#print axioms Layer.pair_poly
#print axioms Layer.split_first
#print axioms Layer.triple_improves
#print axioms Layer.two_transition
#print axioms Layer.optimal_ratio

-- Finite
#print axioms Layer.neighbors
#print axioms Layer.seed
#print axioms Layer.grows
#print axioms Layer.support_bound
#print axioms Layer.finite_search
#print axioms Layer.finite_optimum
#print axioms Layer.budget_free
#print axioms Layer.first_bound

-- Scale
#print axioms Layer.root_sq
#print axioms Layer.root_lo
#print axioms Layer.root_hi
#print axioms Layer.factor_small
#print axioms Layer.error_small
#print axioms Layer.split_identity
#print axioms Layer.acceleration
#print axioms Layer.contraction
#print axioms Layer.log_estimate
#print axioms Layer.step_potential

-- Asymptotic
#print axioms Layer.cumulative
#print axioms Layer.seed_upper
#print axioms Layer.seed_log
#print axioms Layer.seed_potential
#print axioms Layer.layer_asymptotic
#print axioms Layer.count_estimate

-- Stability
#print axioms Layer.base_pos
#print axioms Layer.reverseSlope_range
#print axioms Layer.strain_step
#print axioms Layer.value_step
#print axioms Layer.base_defect
#print axioms Layer.strain_nn
#print axioms Layer.square_deviation
#print axioms Layer.decomposition
#print axioms Layer.reverse_deviation

-- Geometric
#print axioms Layer.scale_profile
#print axioms Layer.homogeneous_bound
#print axioms Layer.geometric_profile
#print axioms Layer.geometric_lower
#print axioms Layer.zero_unattained

-- Expansion
#print axioms Layer.upper_stability
#print axioms Layer.quadratic_upper
#print axioms Layer.volume_pos
#print axioms Layer.tilt_identity
#print axioms Layer.tilt_margin
#print axioms Layer.quadratic_lower
#print axioms Layer.value_expansion
#print axioms Layer.optimizer_stability

-- Stars
#print axioms Layer.no_loop
#print axioms Layer.apart_self
#print axioms Layer.apart_flip
#print axioms Layer.bend_eq
#print axioms Layer.bend_twin
#print axioms Layer.merge_flip
#print axioms Layer.shift_sum
#print axioms Layer.merge_mass
#print axioms Layer.leaves_shift
#print axioms Layer.leaves_locked
#print axioms Layer.score_shift
#print axioms Layer.merge_identity
#print axioms Layer.merge_gain
#print axioms Layer.curvature_nn
#print axioms Layer.curvature_zero

-- Tournament
#print axioms Layer.carries_nn
#print axioms Layer.merge_carries
#print axioms Layer.charge_self
#print axioms Layer.charge_pair
#print axioms Layer.inversion_nn
#print axioms Layer.charge_erase
#print axioms Layer.tournament_profile
#print axioms Layer.score_pairs
#print axioms Layer.tournament_cost
#print axioms Layer.supports_sum
#print axioms Layer.reduction_step
#print axioms Layer.oriented_reduction
#print axioms Layer.oriented_defect
#print axioms Layer.oriented_twins
#print axioms Layer.tournament_order
#print axioms Layer.get_totals
#print axioms Layer.order_pairs
#print axioms Layer.oriented_realizes
#print axioms Layer.oriented_cap

-- Discrete
#print axioms Layer.toss_add
#print axioms Layer.toss_mul
#print axioms Layer.toss_const
#print axioms Layer.toss_witness
#print axioms Layer.toss_first
#print axioms Layer.toss_swap
#print axioms Layer.toss_second
#print axioms Layer.toss_pairs
#print axioms Layer.toss_cross
#print axioms Layer.toss_triples
#print axioms Layer.toss_mixed
#print axioms Layer.toss_tilt
#print axioms Layer.tilted_round
#print axioms Layer.fall3_pos
#print axioms Layer.discrete_lower
#print axioms Layer.discrete_approx
#print axioms Layer.crossPairs_nn
#print axioms Layer.crossPairs_eq
#print axioms Layer.scaled_profile
#print axioms Layer.discrete_identity
#print axioms Layer.discrete_upper

-- Main
#print axioms Layer.order_wins
#print axioms Layer.host_budget
#print axioms Layer.host_transition
#print axioms Layer.least_host_law
#print axioms Layer.density_bounds
