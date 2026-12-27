import Main

/- Passage -/
#print Drift.Profile
#print Drift.Plan
#print Drift.increment
#print Drift.cost
#print Drift.remaining
#print Drift.update
#print Drift.capped
#print Drift.expected

#check Drift.cap_limit
#check Drift.expected_cost

#print axioms Drift.increment_pos
#print axioms Drift.cost_mono
#print axioms Drift.update_mono
#print axioms Drift.bellman
#print axioms Drift.cap_mono
#print axioms Drift.cap_bound
#print axioms Drift.cap_limit
#print axioms Drift.expected_step
#print axioms Drift.expected_edge
#print axioms Drift.expected_cost

/- Blend -/
#print Drift.Layout
#print Drift.Field
#print Drift.Strict
#print Drift.odds
#print Drift.pureTime
#print Drift.traverse
#print Drift.blend
#print Drift.lengthAt
#print Drift.total

#check Drift.mixed_cost
#check Drift.representation

#print axioms Drift.layout_bound
#print axioms Drift.length_bound
#print axioms Drift.odds_nn
#print axioms Drift.before_marker
#print axioms Drift.before_cost
#print axioms Drift.after_odds
#print axioms Drift.mixed_increment
#print axioms Drift.mixed_cost
#print axioms Drift.prefix_blend
#print axioms Drift.representation
#print axioms Drift.blend_add
#print axioms Drift.blend_sub
#print axioms Drift.blend_nonneg
#print axioms Drift.blend_floor
#print axioms Drift.blend_rigid

/- Curvature -/
#print Drift.dist
#print Drift.Shift
#print Drift.floorRate
#print Drift.penalty
#print Drift.slope
#print Drift.loss
#print Drift.SpanShift

#check Drift.slope_step
#check Drift.span_shift
#check Drift.shift_total
#check Drift.shift_rigid

#print axioms Drift.slope_step
#print axioms Drift.step_time
#print axioms Drift.rate_pos
#print axioms Drift.rate_le
#print axioms Drift.slope_bound
#print axioms Drift.penalty_nn
#print axioms Drift.penalty_eq
#print axioms Drift.penalty_down
#print axioms Drift.span_shift
#print axioms Drift.loss_self
#print axioms Drift.loss_nonneg
#print axioms Drift.loss_rigid
#print axioms Drift.shift_total
#print axioms Drift.shift_weak
#print axioms Drift.shift_floor
#print axioms Drift.shift_rigid

/- Layers -/
#print Drift.up
#print Drift.down
#print Drift.Unit
#print Drift.distance
#print Drift.Local
#print Drift.Best

#check Drift.local_iff
#check Drift.stability

#print axioms Drift.up_layout
#print axioms Drift.down_layout
#print axioms Drift.transfers
#print axioms Drift.reverse_transfers
#print axioms Drift.transfer_unit
#print axioms Drift.distance_down
#print axioms Drift.distance_up
#print axioms Drift.blend_congr
#print axioms Drift.local_total
#print axioms Drift.local_loss
#print axioms Drift.local_iff
#print axioms Drift.stability

/- Rigidity -/
#print Drift.Code
#print Drift.readCode
#print Drift.encode
#print Drift.optima
#print Drift.weight

#check Drift.existence
#check Drift.rigid_spans
#check Drift.chain
#check Drift.count_optima

#print axioms Drift.encoded
#print axioms Drift.encoded_layout
#print axioms Drift.encoded_total
#print axioms Drift.mem_optima
#print axioms Drift.existence
#print axioms Drift.best_total
#print axioms Drift.rigid_spans
#print axioms Drift.rigid_point
#print axioms Drift.chain
#print axioms Drift.weight_range
#print axioms Drift.weight_strict
#print axioms Drift.count_optima

/- Attainment -/
#print Drift.medium
#print Drift.anchor
#print Drift.avgLast
#print Drift.shifted
#print Drift.error
#print Drift.supportLine

#check Drift.product_moment
#check Drift.residual
#check Drift.universal_line
#check Drift.shifted_best
#check Drift.count_sharp

#print axioms Drift.strict_medium
#print axioms Drift.square_time
#print axioms Drift.anchor_layout
#print axioms Drift.moment
#print axioms Drift.product_moment
#print axioms Drift.sum_moment
#print axioms Drift.shifted_layout
#print axioms Drift.linear_blend
#print axioms Drift.residual
#print axioms Drift.universal_line
#print axioms Drift.shifted_value
#print axioms Drift.shifted_best
#print axioms Drift.count_sharp

/- Main -/
#print Drift.edgeCost
#print Drift.moves
#print Drift.cutCost

#check Drift.at_marker
#check Drift.background
#check Drift.interlacing
#check Drift.extend_iff
#check Drift.growth
#check Drift.strict_growth
#check Drift.cut_identity
#check Drift.cut_criterion

#print axioms Drift.at_marker
#print axioms Drift.background
#print axioms Drift.no_reverse
#print axioms Drift.no_overshoot
#print axioms Drift.interlacing
#print axioms Drift.extend_iff
#print axioms Drift.growth
#print axioms Drift.strict_growth
#print axioms Drift.edge_identity
#print axioms Drift.cut_identity
#print axioms Drift.cut_criterion
