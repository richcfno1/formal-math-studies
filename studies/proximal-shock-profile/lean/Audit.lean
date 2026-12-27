import Main

/-! Core definitions, principal theorem signatures and the full trust audit. -/

-- Pooling
#print Prox.Request
#print Prox.duration
#print Prox.half
#print Prox.Step
#print Prox.request
#print Prox.Fits
#print Prox.cost
#print Prox.Eligible
#print Prox.score
#print Prox.distance
#print Prox.Ordered

-- Forward
#print Prox.dot
#print Prox.sq
#print Prox.Plane
#print Prox.Supports
#print Prox.ConvexObjective
#print Prox.Minimum
#print Prox.shock
#print Prox.Proximal
#print Prox.Move
#print Prox.Run
#print Prox.finish

-- Backward
#print Prox.blend
#print Prox.slack
#print Prox.sweep
#print Prox.Aligned

-- Witness
#print Prox.liftVec
#print Prox.hinge
#print Prox.Nice
#print Prox.time
#print Prox.Scaled

-- Profile
#print Prox.Attains
#print Prox.Uniform
#print Prox.Feasible
#print Prox.separated
#print Prox.ramp

-- Main
#print Prox.scale
#print Prox.allocate
#print Prox.spend
#print Prox.mass
#print Prox.Suffixes
#print Prox.Gain

#check Prox.calibrate
#check Prox.score_stability
#check Prox.step_iff
#check Prox.slack_identity
#check Prox.gap_with_loss
#check Prox.build
#check Prox.calibrated_sharp
#check Prox.alignment
#check Prox.profile_unique
#check Prox.exact_profile
#check Prox.dual_iff
#check Prox.pooled_iff
#check Prox.initial_only
#check Prox.separated_value
#check Prox.scalar_bound
#check Prox.scalar_attained
#check Prox.gain_iff
#check Prox.energy_frontier
#check Prox.order_effect

-- Pooling
#print axioms Prox.duration_append
#print axioms Prox.half_append
#print axioms Prox.duration_pos
#print axioms Prox.half_nonneg
#print axioms Prox.smallest_prefix
#print axioms Prox.fits_start
#print axioms Prox.piece
#print axioms Prox.pool
#print axioms Prox.calibrate
#print axioms Prox.fits_order
#print axioms Prox.fits_score
#print axioms Prox.score_stability
#print axioms Prox.distance_nonneg
#print axioms Prox.distance_zero

-- Forward
#print axioms Prox.sq_nn
#print axioms Prox.sq_zero
#print axioms Prox.supported_convex
#print axioms Prox.prox_identity
#print axioms Prox.proximal_iff
#print axioms Prox.plane_contact
#print axioms Prox.minimum_support

-- Backward
#print axioms Prox.blend_eq
#print axioms Prox.mix_plane
#print axioms Prox.move_plane
#print axioms Prox.slack_identity
#print axioms Prox.slack_nonneg
#print axioms Prox.transfer
#print axioms Prox.backward
#print axioms Prox.gap_with_loss
#print axioms Prox.zero_loss

-- Witness
#print axioms Prox.hinge_support
#print axioms Prox.hinge_nice
#print axioms Prox.scaled_run
#print axioms Prox.lift_shock
#print axioms Prox.lift_run
#print axioms Prox.build

-- Profile
#print axioms Prox.calibrated_upper
#print axioms Prox.calibrated_lower
#print axioms Prox.calibrated_sharp
#print axioms Prox.alignment
#print axioms Prox.score_bound
#print axioms Prox.profile_unique
#print axioms Prox.exact_profile
#print axioms Prox.dual_iff
#print axioms Prox.pooled_iff
#print axioms Prox.initial_only
#print axioms Prox.step_iff
#print axioms Prox.separated_value
#print axioms Prox.scalar_estimate
#print axioms Prox.scalar_bound
#print axioms Prox.ramp_support
#print axioms Prox.ramp_min
#print axioms Prox.scalar_attained

-- Main
#print axioms Prox.allocate_length
#print axioms Prox.weighted_score
#print axioms Prox.suffix_gain
#print axioms Prox.switch_test
#print axioms Prox.ordered_switch
#print axioms Prox.gain_iff
#print axioms Prox.heaviest_suffix
#print axioms Prox.energy_frontier
#print axioms Prox.order_effect
