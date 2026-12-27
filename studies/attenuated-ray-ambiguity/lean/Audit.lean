import Main

#print RayMask.Point
#print RayMask.Grid
#print RayMask.Channel
#print RayMask.diff
#print RayMask.scan
#print RayMask.weave
#print RayMask.sweep
#print RayMask.Active
#print RayMask.Ends
#print RayMask.RightBounded
#print RayMask.Silent
#print RayMask.Plan
#print RayMask.Separate
#print RayMask.Good
#print RayMask.Hidden
#print RayMask.weighted
#print RayMask.moment
#print RayMask.Mask
#print RayMask.On
#print RayMask.Within
#print RayMask.next
#print RayMask.ray
#print RayMask.Solid
#print RayMask.ConvexFor
#print RayMask.cut
#print RayMask.core
#print RayMask.pixel
#print RayMask.delta
#print RayMask.productMap
#print RayMask.embed
#print RayMask.synth
#print RayMask.ghosts
#print RayMask.finiteGhosts
#print RayMask.Agree
#print RayMask.restrictCore
#print RayMask.Probe
#print RayMask.Space
#print RayMask.BoundedMask
#print RayMask.Detects
#print RayMask.residual
#print RayMask.residualFinite
#print RayMask.Scenarios
#print RayMask.Full
#print RayMask.constraints
#print RayMask.Fits
#print RayMask.Confusable
#print RayMask.Corrects
#print RayMask.grow
#print RayMask.spread
#print RayMask.zone
#print RayMask.Positive
#print RayMask.Alternates
#print RayMask.stripe
#print RayMask.box
#print RayMask.leftLoss
#print RayMask.rightLoss
#print RayMask.excursion
#print RayMask.mixed
#print RayMask.splitMask
#print RayMask.gapImage

#check RayMask.parts
#check RayMask.scan_diff
#check RayMask.diff_scan
#check RayMask.sweep_weave
#check RayMask.weave_sweep
#check RayMask.diff_comm
#check RayMask.scan_comm
#check RayMask.pass
#check RayMask.sweep_append
#check RayMask.scan_bounded
#check RayMask.sweep_bounded
#check RayMask.extend_end
#check RayMask.scan_tail
#check RayMask.final_end
#check RayMask.readings
#check RayMask.right_shift
#check RayMask.coprime_tail
#check RayMask.join_two
#check RayMask.join_one
#check RayMask.combine
#check RayMask.active_append
#check RayMask.sweep_swap
#check RayMask.silence_append
#check RayMask.packet_iff
#check RayMask.scan_weighted
#check RayMask.moment_step
#check RayMask.moment_register
#check RayMask.readings_stages
#check RayMask.moments_iff
#check RayMask.bounded_on
#check RayMask.ends_on
#check RayMask.mem_cut
#check RayMask.core_sub
#check RayMask.next_ray
#check RayMask.solid_cut
#check RayMask.diff_on
#check RayMask.weave_on
#check RayMask.earlier
#check RayMask.later
#check RayMask.shrink
#check RayMask.shrink_all
#check RayMask.factorization
#check RayMask.product_eq
#check RayMask.embed_at
#check RayMask.embedded
#check RayMask.coordinates
#check RayMask.synth_eq
#check RayMask.synth_injective
#check RayMask.ghosts_iff
#check RayMask.dimension
#check RayMask.sweep_sub
#check RayMask.agree_iff
#check RayMask.sub_on
#check RayMask.same_data
#check RayMask.leading
#check RayMask.core_unique
#check RayMask.core_coordinates
#check RayMask.calibrated
#check RayMask.avoid
#check RayMask.one_mask
#check RayMask.witness_row
#check RayMask.residual_iff
#check RayMask.subspace
#check RayMask.hyperplane
#check RayMask.after_one
#check RayMask.lower_bound
#check RayMask.count
#check RayMask.listed
#check RayMask.all_on
#check RayMask.full_step
#check RayMask.universal
#check RayMask.rank_floor
#check RayMask.thin
#check RayMask.suffix_collision
#check RayMask.dim_zero
#check RayMask.necessary_probes
#check RayMask.sharp_probes
#check RayMask.design
#check RayMask.grow_zero
#check RayMask.grow_succ
#check RayMask.spread_on
#check RayMask.ghost_on
#check RayMask.stripe_sign
#check RayMask.sign_on
#check RayMask.sign_step
#check RayMask.sign_product
#check RayMask.simultaneous
#check RayMask.box_mem
#check RayMask.box_size
#check RayMask.box_cut
#check RayMask.box_core
#check RayMask.losses
#check RayMask.rectangle
#check RayMask.time_box
#check RayMask.solid_box
#check RayMask.pixel_ambiguity
#check RayMask.harmless_holes
#check RayMask.rectangular_design
#check RayMask.mixed_capacity
#check RayMask.missing_middle

#print axioms RayMask.Point
#print axioms RayMask.Grid
#print axioms RayMask.Channel
#print axioms RayMask.diff
#print axioms RayMask.scan
#print axioms RayMask.weave
#print axioms RayMask.sweep
#print axioms RayMask.Active
#print axioms RayMask.Ends
#print axioms RayMask.RightBounded
#print axioms RayMask.Silent
#print axioms RayMask.Plan
#print axioms RayMask.Separate
#print axioms RayMask.Good
#print axioms RayMask.Hidden
#print axioms RayMask.weighted
#print axioms RayMask.moment
#print axioms RayMask.Mask
#print axioms RayMask.On
#print axioms RayMask.Within
#print axioms RayMask.next
#print axioms RayMask.ray
#print axioms RayMask.Solid
#print axioms RayMask.ConvexFor
#print axioms RayMask.cut
#print axioms RayMask.core
#print axioms RayMask.pixel
#print axioms RayMask.delta
#print axioms RayMask.productMap
#print axioms RayMask.embed
#print axioms RayMask.synth
#print axioms RayMask.ghosts
#print axioms RayMask.finiteGhosts
#print axioms RayMask.Agree
#print axioms RayMask.restrictCore
#print axioms RayMask.Probe
#print axioms RayMask.Space
#print axioms RayMask.BoundedMask
#print axioms RayMask.Detects
#print axioms RayMask.residual
#print axioms RayMask.residualFinite
#print axioms RayMask.Scenarios
#print axioms RayMask.Full
#print axioms RayMask.constraints
#print axioms RayMask.Fits
#print axioms RayMask.Confusable
#print axioms RayMask.Corrects
#print axioms RayMask.grow
#print axioms RayMask.spread
#print axioms RayMask.zone
#print axioms RayMask.Positive
#print axioms RayMask.Alternates
#print axioms RayMask.stripe
#print axioms RayMask.box
#print axioms RayMask.leftLoss
#print axioms RayMask.rightLoss
#print axioms RayMask.excursion
#print axioms RayMask.mixed
#print axioms RayMask.splitMask
#print axioms RayMask.gapImage
#print axioms RayMask.parts
#print axioms RayMask.scan_diff
#print axioms RayMask.diff_scan
#print axioms RayMask.sweep_weave
#print axioms RayMask.weave_sweep
#print axioms RayMask.diff_comm
#print axioms RayMask.scan_comm
#print axioms RayMask.pass
#print axioms RayMask.sweep_append
#print axioms RayMask.scan_bounded
#print axioms RayMask.sweep_bounded
#print axioms RayMask.extend_end
#print axioms RayMask.scan_tail
#print axioms RayMask.final_end
#print axioms RayMask.readings
#print axioms RayMask.right_shift
#print axioms RayMask.coprime_tail
#print axioms RayMask.join_two
#print axioms RayMask.join_one
#print axioms RayMask.combine
#print axioms RayMask.active_append
#print axioms RayMask.sweep_swap
#print axioms RayMask.silence_append
#print axioms RayMask.packet_iff
#print axioms RayMask.scan_weighted
#print axioms RayMask.moment_step
#print axioms RayMask.moment_register
#print axioms RayMask.readings_stages
#print axioms RayMask.moments_iff
#print axioms RayMask.bounded_on
#print axioms RayMask.ends_on
#print axioms RayMask.mem_cut
#print axioms RayMask.core_sub
#print axioms RayMask.next_ray
#print axioms RayMask.solid_cut
#print axioms RayMask.diff_on
#print axioms RayMask.weave_on
#print axioms RayMask.earlier
#print axioms RayMask.later
#print axioms RayMask.shrink
#print axioms RayMask.shrink_all
#print axioms RayMask.factorization
#print axioms RayMask.product_eq
#print axioms RayMask.embed_at
#print axioms RayMask.embedded
#print axioms RayMask.coordinates
#print axioms RayMask.synth_eq
#print axioms RayMask.synth_injective
#print axioms RayMask.ghosts_iff
#print axioms RayMask.dimension
#print axioms RayMask.sweep_sub
#print axioms RayMask.agree_iff
#print axioms RayMask.sub_on
#print axioms RayMask.same_data
#print axioms RayMask.leading
#print axioms RayMask.core_unique
#print axioms RayMask.core_coordinates
#print axioms RayMask.calibrated
#print axioms RayMask.avoid
#print axioms RayMask.one_mask
#print axioms RayMask.witness_row
#print axioms RayMask.residual_iff
#print axioms RayMask.subspace
#print axioms RayMask.hyperplane
#print axioms RayMask.after_one
#print axioms RayMask.lower_bound
#print axioms RayMask.count
#print axioms RayMask.listed
#print axioms RayMask.all_on
#print axioms RayMask.full_step
#print axioms RayMask.universal
#print axioms RayMask.rank_floor
#print axioms RayMask.thin
#print axioms RayMask.suffix_collision
#print axioms RayMask.dim_zero
#print axioms RayMask.necessary_probes
#print axioms RayMask.sharp_probes
#print axioms RayMask.design
#print axioms RayMask.grow_zero
#print axioms RayMask.grow_succ
#print axioms RayMask.spread_on
#print axioms RayMask.ghost_on
#print axioms RayMask.stripe_sign
#print axioms RayMask.sign_on
#print axioms RayMask.sign_step
#print axioms RayMask.sign_product
#print axioms RayMask.simultaneous
#print axioms RayMask.box_mem
#print axioms RayMask.box_size
#print axioms RayMask.box_cut
#print axioms RayMask.box_core
#print axioms RayMask.losses
#print axioms RayMask.rectangle
#print axioms RayMask.time_box
#print axioms RayMask.solid_box
#print axioms RayMask.pixel_ambiguity
#print axioms RayMask.harmless_holes
#print axioms RayMask.rectangular_design
#print axioms RayMask.mixed_capacity
#print axioms RayMask.missing_middle
