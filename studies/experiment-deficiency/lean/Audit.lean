import Main

/-! Core definitions, main statements and dependencies of every theorem. -/

#print RankRisk.Prob
#print RankRisk.Ranked
#print RankRisk.u
#print RankRisk.Joint
#print RankRisk.Experiment
#print RankRisk.joint
#print RankRisk.col
#print RankRisk.profile
#print RankRisk.cost
#print RankRisk.loss
#print RankRisk.deficiency
#print RankRisk.Bracket
#print RankRisk.above
#print RankRisk.nextVal
#print RankRisk.size
#print RankRisk.layer
#print RankRisk.vertex
#print RankRisk.ceiling
#print RankRisk.orbit
#print RankRisk.weights
#print RankRisk.shapes
#print RankRisk.realize
#print RankRisk.energy
#print RankRisk.variance
#print RankRisk.gain
#print RankRisk.score
#print RankRisk.ideal
#print RankRisk.Prefix
#print RankRisk.Face
#print RankRisk.spike
#print RankRisk.blend
#print RankRisk.Feasible
#print RankRisk.MinLoss
#print RankRisk.reward
#print RankRisk.Game
#print RankRisk.listReward
#print RankRisk.Admissible
#print RankRisk.Phase
#print RankRisk.collision
#print RankRisk.orderedCol
#print RankRisk.meanRank

#check RankRisk.table_frontier
#check RankRisk.attainable_interval
#check RankRisk.phase_exists
#check RankRisk.phase_nonempty
#check RankRisk.finite_signals
#check RankRisk.simulator_formula
#check RankRisk.table_region
#check RankRisk.represent
#check RankRisk.sim_eq
#check RankRisk.exact_simulator
#check RankRisk.duality
#check RankRisk.convex_bounds
#check RankRisk.convex_range
#check RankRisk.realize_profile
#check RankRisk.realize_cost
#check RankRisk.collision_range
#check RankRisk.collision_frontier
#check RankRisk.split_identity
#check RankRisk.inverse_bound
#check RankRisk.floor_eq
#check RankRisk.ceiling_eq
#check RankRisk.phase_criterion

-- Experiment
#print axioms RankRisk.valid_joint
#print axioms RankRisk.col_order
#print axioms RankRisk.profile_ranked
#print axioms RankRisk.flat_sum
#print axioms RankRisk.flat_pos
#print axioms RankRisk.flat_ranked
#print axioms RankRisk.represent

-- Simulation
#print axioms RankRisk.pos_balance
#print axioms RankRisk.pos_exact
#print axioms RankRisk.ranked_loss
#print axioms RankRisk.rank_bound
#print axioms RankRisk.sim_lower
#print axioms RankRisk.sim_eq
#print axioms RankRisk.interpolate

-- Threshold
#print axioms RankRisk.deficiency_sum
#print axioms RankRisk.subset_bound
#print axioms RankRisk.flat_case
#print axioms RankRisk.pivot
#print axioms RankRisk.threshold
#print axioms RankRisk.exact_simulator

-- Layers
#print axioms RankRisk.size_pos
#print axioms RankRisk.layer_nonneg
#print axioms RankRisk.vertex_ranked
#print axioms RankRisk.telescope
#print axioms RankRisk.mixture
#print axioms RankRisk.layer_prob
#print axioms RankRisk.layer_mean
#print axioms RankRisk.jensen
#print axioms RankRisk.vertex_bound
#print axioms RankRisk.convex_bounds

-- Realize
#print axioms RankRisk.orbit_cost
#print axioms RankRisk.weights_prob
#print axioms RankRisk.shapes_ranked
#print axioms RankRisk.realize_cost
#print axioms RankRisk.realize_profile
#print axioms RankRisk.segment
#print axioms RankRisk.convex_range

-- Collision
#print axioms RankRisk.variance_nonneg
#print axioms RankRisk.variance_zero
#print axioms RankRisk.variance_expansion
#print axioms RankRisk.collision_lower
#print axioms RankRisk.energy_le
#print axioms RankRisk.energy_eq
#print axioms RankRisk.collision_upper
#print axioms RankRisk.collision_upper_eq
#print axioms RankRisk.vertex_energy
#print axioms RankRisk.collision_range

-- Split
#print axioms RankRisk.flat_mul
#print axioms RankRisk.card_id
#print axioms RankRisk.gain_formula
#print axioms RankRisk.gain_masses
#print axioms RankRisk.gain_cap
#print axioms RankRisk.split_sum
#print axioms RankRisk.part_pos
#print axioms RankRisk.ideal_masses
#print axioms RankRisk.ideal_ranked
#print axioms RankRisk.ideal_dot
#print axioms RankRisk.energy_ideal
#print axioms RankRisk.split_identity

-- Faces
#print axioms RankRisk.face_value
#print axioms RankRisk.first_mem
#print axioms RankRisk.ideal_face
#print axioms RankRisk.spike_face
#print axioms RankRisk.blend_face
#print axioms RankRisk.face_fill

-- Frontier
#print axioms RankRisk.minLoss_iff
#print axioms RankRisk.cut_exists
#print axioms RankRisk.lower_frontier
#print axioms RankRisk.necessary
#print axioms RankRisk.sufficient
#print axioms RankRisk.collision_frontier
#print axioms RankRisk.sharp_face

-- Decisions
#print axioms RankRisk.gain_le_loss
#print axioms RankRisk.list_game
#print axioms RankRisk.list_payoff
#print axioms RankRisk.duality

-- Phases
#print axioms RankRisk.phase_exists
#print axioms RankRisk.score_ratio
#print axioms RankRisk.phase_min
#print axioms RankRisk.phase_criterion
#print axioms RankRisk.attainable_interval

-- RankEquality
#print axioms RankRisk.profile_first
#print axioms RankRisk.surplus
#print axioms RankRisk.ceiling_eq
#print axioms RankRisk.inverse_bound
#print axioms RankRisk.floor_eq
#print axioms RankRisk.phase_nonempty

-- Main
#print axioms RankRisk.rank_eq
#print axioms RankRisk.collision_eq
#print axioms RankRisk.simulator_formula
#print axioms RankRisk.table_region
#print axioms RankRisk.table_frontier
#print axioms RankRisk.finite_signals
