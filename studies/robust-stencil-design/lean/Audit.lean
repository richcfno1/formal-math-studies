import Main

#print Stencil.Nodes
#print Stencil.Grid
#print Stencil.others
#print Stencil.choices
#print Stencil.gap
#print Stencil.den
#print Stencil.term
#print Stencil.row
#print Stencil.cost
#print Stencil.target
#print Stencil.weight
#print Stencil.estimate
#print Stencil.Bounds
#print Stencil.gm
#print Stencil.middle
#print Stencil.cross
#print Stencil.RangeOK
#print Stencil.Jitter
#print Stencil.realize
#print Stencil.corner
#print Stencil.Design
#print Stencil.worst
#print Stencil.penalty
#print Stencil.Optimal
#print Stencil.Safe
#print Stencil.trial
#print Stencil.factor
#print Stencil.Pinch

#check Stencil.other_iff
#check Stencil.choices_exist
#check Stencil.gap_pos
#check Stencil.gap_max
#check Stencil.den_pos
#check Stencil.term_pos
#check Stencil.row_nonneg
#check Stencil.le_row
#check Stencil.le_cost
#check Stencil.row_floor
#check Stencil.spacing_cost
#check Stencil.abs_weight
#check Stencil.reproduces
#check Stencil.achieve
#check Stencil.adverse
#check Stencil.unbeatability
#check Stencil.gm_mono
#check Stencil.gm_self
#check Stencil.gm_strict
#check Stencil.gm_scale
#check Stencil.gm_am
#check Stencil.gm_cap
#check Stencil.gm_sq
#check Stencil.slack_scalar
#check Stencil.gm_grid
#check Stencil.gap_gain
#check Stencil.gap_compare
#check Stencil.middle_product
#check Stencil.den_gain
#check Stencil.den_middle
#check Stencil.row_gain
#check Stencil.row_middle
#check Stencil.cost_gain
#check Stencil.cost_strict
#check Stencil.corner_mem
#check Stencil.physical
#check Stencil.midpoint_design
#check Stencil.realize_middle
#check Stencil.choose_corner
#check Stencil.corner_cost
#check Stencil.continuous_cost
#check Stencil.continuous_worst
#check Stencil.interior_split
#check Stencil.extremal_endpoint
#check Stencil.all_realizations
#check Stencil.robust_radius
#check Stencil.cross_floor
#check Stencil.penalty_zero
#check Stencil.penalty_pos
#check Stencil.realized_modulus
#check Stencil.robust_modulus
#check Stencil.growth
#check Stencil.rigid
#check Stencil.compact_safe
#check Stencil.safe_design
#check Stencil.margin
#check Stencil.cost_safe
#check Stencil.optimum_exists
#check Stencil.feasible_below
#check Stencil.feasible_only
#check Stencil.feasible_iff
#check Stencil.pinch_gap
#check Stencil.factor_strict
#check Stencil.factor_weak
#check Stencil.factor_product
#check Stencil.pinch_strict
#check Stencil.set_jitter
#check Stencil.set_right
#check Stencil.endpoints
#check Stencil.full_span
#check Stencil.unique_nominal
#check Stencil.minimax
#check Stencil.dimension_threshold
#check Stencil.adversary
#check Stencil.two_node

#print axioms Stencil.other_iff
#print axioms Stencil.choices_exist
#print axioms Stencil.gap_pos
#print axioms Stencil.gap_max
#print axioms Stencil.den_pos
#print axioms Stencil.term_pos
#print axioms Stencil.row_nonneg
#print axioms Stencil.le_row
#print axioms Stencil.le_cost
#print axioms Stencil.row_floor
#print axioms Stencil.spacing_cost
#print axioms Stencil.abs_weight
#print axioms Stencil.reproduces
#print axioms Stencil.achieve
#print axioms Stencil.adverse
#print axioms Stencil.unbeatability
#print axioms Stencil.gm_mono
#print axioms Stencil.gm_self
#print axioms Stencil.gm_strict
#print axioms Stencil.gm_scale
#print axioms Stencil.gm_am
#print axioms Stencil.gm_cap
#print axioms Stencil.gm_sq
#print axioms Stencil.slack_scalar
#print axioms Stencil.gm_grid
#print axioms Stencil.gap_gain
#print axioms Stencil.gap_compare
#print axioms Stencil.middle_product
#print axioms Stencil.den_gain
#print axioms Stencil.den_middle
#print axioms Stencil.row_gain
#print axioms Stencil.row_middle
#print axioms Stencil.cost_gain
#print axioms Stencil.cost_strict
#print axioms Stencil.corner_mem
#print axioms Stencil.physical
#print axioms Stencil.midpoint_design
#print axioms Stencil.realize_middle
#print axioms Stencil.choose_corner
#print axioms Stencil.corner_cost
#print axioms Stencil.continuous_cost
#print axioms Stencil.continuous_worst
#print axioms Stencil.interior_split
#print axioms Stencil.extremal_endpoint
#print axioms Stencil.all_realizations
#print axioms Stencil.robust_radius
#print axioms Stencil.cross_floor
#print axioms Stencil.penalty_zero
#print axioms Stencil.penalty_pos
#print axioms Stencil.realized_modulus
#print axioms Stencil.robust_modulus
#print axioms Stencil.growth
#print axioms Stencil.rigid
#print axioms Stencil.compact_safe
#print axioms Stencil.safe_design
#print axioms Stencil.margin
#print axioms Stencil.cost_safe
#print axioms Stencil.optimum_exists
#print axioms Stencil.feasible_below
#print axioms Stencil.feasible_only
#print axioms Stencil.feasible_iff
#print axioms Stencil.pinch_gap
#print axioms Stencil.factor_strict
#print axioms Stencil.factor_weak
#print axioms Stencil.factor_product
#print axioms Stencil.pinch_strict
#print axioms Stencil.set_jitter
#print axioms Stencil.set_right
#print axioms Stencil.endpoints
#print axioms Stencil.full_span
#print axioms Stencil.unique_nominal
#print axioms Stencil.minimax
#print axioms Stencil.dimension_threshold
#print axioms Stencil.adversary
#print axioms Stencil.two_node
