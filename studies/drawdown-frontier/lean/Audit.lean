import Main

/-! Core definitions, main statements and dependencies of every theorem. -/

#print RecordLaw.Payoff
#print RecordLaw.Law
#print RecordLaw.Floor
#print RecordLaw.State
#print RecordLaw.freeze
#print RecordLaw.push
#print RecordLaw.fork
#print RecordLaw.Attain
#print RecordLaw.Plan
#print RecordLaw.win
#print RecordLaw.ladder
#print RecordLaw.family
#print RecordLaw.Balance
#print RecordLaw.inverse
#print RecordLaw.decode
#print RecordLaw.atom
#print RecordLaw.simplex
#print RecordLaw.encode
#print RecordLaw.spot
#print RecordLaw.survive
#print RecordLaw.Rising
#print RecordLaw.floorRate
#print RecordLaw.peak
#print RecordLaw.factor
#print RecordLaw.cost
#print RecordLaw.baseCost
#print RecordLaw.slope
#print RecordLaw.loss
#print RecordLaw.deviation
#print RecordLaw.geometric
#print RecordLaw.penalty
#print RecordLaw.optimal
#print RecordLaw.value
#print RecordLaw.minSurvival
#print RecordLaw.Supported
#print RecordLaw.growth

#check RecordLaw.hull_iff
#check RecordLaw.unique_mixture
#check RecordLaw.intrinsic_test
#check RecordLaw.finite_test
#check RecordLaw.at_floor
#check RecordLaw.exposed
#check RecordLaw.inverse_ladder
#check RecordLaw.right_inverse
#check RecordLaw.decoded_plan
#check RecordLaw.signed_decode
#check RecordLaw.survive_pos
#check RecordLaw.inverse_bound
#check RecordLaw.inverse_sharp
#check RecordLaw.peak_product
#check RecordLaw.completion_product
#check RecordLaw.budget
#check RecordLaw.penalty_lower
#check RecordLaw.least_cost
#check RecordLaw.arbitrary_cap
#check RecordLaw.peak_frontier
#check RecordLaw.realize_max
#check RecordLaw.stability
#check RecordLaw.complete_min
#check RecordLaw.control
#check RecordLaw.control_sharp

-- Trees
#print axioms RecordLaw.current
#print axioms RecordLaw.constant_tree
#print axioms RecordLaw.win_bounds
#print axioms RecordLaw.ladder_tree

-- Mix
#print axioms RecordLaw.tree_convex
#print axioms RecordLaw.implement
#print axioms RecordLaw.floor_hull

-- Lift
#print axioms RecordLaw.affine_start
#print axioms RecordLaw.lift_plan
#print axioms RecordLaw.lift_child

-- Reduction
#print axioms RecordLaw.surplus_sum
#print axioms RecordLaw.floor_fork
#print axioms RecordLaw.combine
#print axioms RecordLaw.reduce_tree
#print axioms RecordLaw.hull_iff

-- Decode
#print axioms RecordLaw.win_positive
#print axioms RecordLaw.inverse_flat
#print axioms RecordLaw.evaluate
#print axioms RecordLaw.inverse_ladder

-- Simplex
#print axioms RecordLaw.encoded_tree
#print axioms RecordLaw.decoded_plan
#print axioms RecordLaw.decoded_encoded
#print axioms RecordLaw.unique_mixture
#print axioms RecordLaw.membership

-- Recovery
#print axioms RecordLaw.flat_plan
#print axioms RecordLaw.flat_ladder
#print axioms RecordLaw.right_inverse
#print axioms RecordLaw.reconstruct
#print axioms RecordLaw.path_test
#print axioms RecordLaw.unique_max
#print axioms RecordLaw.exposed

-- Sensitivity
#print axioms RecordLaw.survive_pos
#print axioms RecordLaw.inverse_bound
#print axioms RecordLaw.inverse_sharp

-- Peak
#print axioms RecordLaw.rate_floor
#print axioms RecordLaw.peak_flat
#print axioms RecordLaw.peak_range
#print axioms RecordLaw.factor_pos
#print axioms RecordLaw.cost_pos
#print axioms RecordLaw.peak_product
#print axioms RecordLaw.completion_product

-- Loss
#print axioms RecordLaw.base_pos
#print axioms RecordLaw.slope_pos
#print axioms RecordLaw.sqrt_slack
#print axioms RecordLaw.local_loss
#print axioms RecordLaw.deviation_nonneg
#print axioms RecordLaw.deviation_zero

-- Product
#print axioms RecordLaw.log_budget
#print axioms RecordLaw.budget
#print axioms RecordLaw.penalty_lower
#print axioms RecordLaw.least_cost

-- Geometric
#print axioms RecordLaw.geometric_length
#print axioms RecordLaw.geometric_peak
#print axioms RecordLaw.geometric_rising
#print axioms RecordLaw.geometric_plan
#print axioms RecordLaw.geometric_cost
#print axioms RecordLaw.realize_max

-- Optimality
#print axioms RecordLaw.plan_peak
#print axioms RecordLaw.peak_frontier
#print axioms RecordLaw.plan_stability
#print axioms RecordLaw.stability

-- Condition
#print axioms RecordLaw.complete_min
#print axioms RecordLaw.coefficient_pos
#print axioms RecordLaw.control
#print axioms RecordLaw.control_sharp

-- FiniteMass
#print axioms RecordLaw.atom_mass
#print axioms RecordLaw.enlarge
#print axioms RecordLaw.combine_mass
#print axioms RecordLaw.prepend_mass
#print axioms RecordLaw.positive_mass
#print axioms RecordLaw.positive_iff

-- Criterion
#print axioms RecordLaw.inverse_mass
#print axioms RecordLaw.signed_decode
#print axioms RecordLaw.finite_test
#print axioms RecordLaw.record_simplex
#print axioms RecordLaw.intrinsic_test

-- Main
#print axioms RecordLaw.at_floor
#print axioms RecordLaw.cap_growth
#print axioms RecordLaw.arbitrary_cap
