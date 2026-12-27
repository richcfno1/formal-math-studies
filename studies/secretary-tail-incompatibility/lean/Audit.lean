import Main

/- Masks -/
#print Tail.Mask
#print Tail.join
#print Tail.noneP
#print Tail.weight
#print Tail.avg

#check Tail.avg_join

#print axioms Tail.none_bounds
#print axioms Tail.none_join
#print axioms Tail.weight_nn
#print axioms Tail.weight_nil
#print axioms Tail.binary_prod
#print axioms Tail.factor
#print axioms Tail.total
#print axioms Tail.avg_const
#print axioms Tail.avg_add
#print axioms Tail.avg_sub
#print axioms Tail.avg_mul
#print axioms Tail.avg_mono
#print axioms Tail.avg_single
#print axioms Tail.avg_active
#print axioms Tail.joint_factor
#print axioms Tail.avg_join
#print axioms Tail.singleton_mass
#print axioms Tail.singleton_bounds
#print axioms Tail.union_bound
#print axioms Tail.few_active

/- Smoothing -/
#print Tail.ramp
#print Tail.flat
#print Tail.share
#print Tail.limit

#check Tail.smooth
#check Tail.flat_formula
#check Tail.limit_bounds

#print axioms Tail.card_pgf
#print axioms Tail.integral_share
#print axioms Tail.ramp_ge
#print axioms Tail.ramp_tangent
#print axioms Tail.smooth_point
#print axioms Tail.smooth
#print axioms Tail.flat_formula
#print axioms Tail.flat_one
#print axioms Tail.limit_bounds

/- Contest -/
#print Tail.score
#print Tail.response
#print Tail.reach

#check Tail.finite_bound
#check Tail.kernel_bound

#print axioms Tail.score_ge
#print axioms Tail.two_gain
#print axioms Tail.named
#print axioms Tail.two_response
#print axioms Tail.simple_response
#print axioms Tail.response_nil
#print axioms Tail.finite_bound
#print axioms Tail.union_response
#print axioms Tail.upper_response
#print axioms Tail.finite_root
#print axioms Tail.kernel_bound

/- Coupling -/
#print Tail.loss
#print Tail.surcharge

#check Tail.coupled
#check Tail.coupled_limit
#check Tail.strict_gap

#print axioms Tail.mean_loss
#print axioms Tail.loss_nn
#print axioms Tail.hit_label
#print axioms Tail.coupled_node
#print axioms Tail.coupled
#print axioms Tail.coupled_limit
#print axioms Tail.strict_gap

/- Rigidity -/
#print Tail.balance
#print Tail.dispersion
#print Tail.defect

#check Tail.exclusion
#check Tail.equalization
#check Tail.concentration

#print axioms Tail.prod_pair
#print axioms Tail.balance_none
#print axioms Tail.dispersion_sq
#print axioms Tail.point_gain
#print axioms Tail.gain
#print axioms Tail.one_coordinate
#print axioms Tail.exclusion
#print axioms Tail.equalization
#print axioms Tail.both_labels
#print axioms Tail.concentration

/- Main -/
#print Tail.pivot
#print Tail.spread
#print Tail.Below
#print Tail.Market
#print Tail.ratio
#print Tail.chance
#print Tail.key
#print Tail.cost
#print Tail.gap
#print Tail.correction
#print Tail.excess
#print Tail.Approachable

#check Tail.attain
#check Tail.equality
#check Tail.finite_rate
#check Tail.horizon_lower
#check Tail.all_horizons
#check Tail.pair_gap
#check Tail.aggregate
#check Tail.sharp_profile

#print axioms Tail.pivot_none
#print axioms Tail.spread_none
#print axioms Tail.singleton_score
#print axioms Tail.pivot_reach
#print axioms Tail.attain
#print axioms Tail.mask_ext
#print axioms Tail.equality
#print axioms Tail.log_strict
#print axioms Tail.finite_rate
#print axioms Tail.horizon_lower
#print axioms Tail.all_horizons
#print axioms Tail.miss_pos
#print axioms Tail.ratio_eq
#print axioms Tail.ratio_join
#print axioms Tail.none_ratio
#print axioms Tail.ratio_chain
#print axioms Tail.nonnegative
#print axioms Tail.pair_gap
#print axioms Tail.aggregate
#print axioms Tail.correction_positive
#print axioms Tail.sharp_profile
