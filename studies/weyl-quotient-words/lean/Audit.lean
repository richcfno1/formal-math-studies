import Main

/-! Mathematical definitions, principal statements and dependencies. -/

#print WeylWalk.Step
#print WeylWalk.Word
#print WeylWalk.flip
#print WeylWalk.dual
#print WeylWalk.next
#print WeylWalk.weight
#print WeylWalk.target
#print WeylWalk.gain
#print WeylWalk.Alive
#print WeylWalk.Agree
#print WeylWalk.Tests
#print WeylWalk.operator
#print WeylWalk.act
#print WeylWalk.Same
#print WeylWalk.Tape
#print WeylWalk.basis
#print WeylWalk.raise
#print WeylWalk.lower
#print WeylWalk.gen
#print WeylWalk.Relations
#print WeylWalk.QuotientW
#print WeylWalk.generator
#print WeylWalk.image
#print WeylWalk.delta
#print WeylWalk.net
#print WeylWalk.dip
#print WeylWalk.rise
#print WeylWalk.Active
#print WeylWalk.ups
#print WeylWalk.downs
#print WeylWalk.Shape
#print WeylWalk.shortest
#print WeylWalk.route
#print WeylWalk.isolate
#print WeylWalk.falls
#print WeylWalk.forbidden
#print WeylWalk.excluded
#print WeylWalk.trap
#print WeylWalk.weave
#print WeylWalk.sweep
#print WeylWalk.pattern
#print WeylWalk.amplitude
#print WeylWalk.window
#print WeylWalk.hold
#print WeylWalk.Separates
#print WeylWalk.longWord
#print WeylWalk.shortWord

#check WeylWalk.classify
#check WeylWalk.motivating_pair
#check WeylWalk.word_tests
#check WeylWalk.dual_tests
#check WeylWalk.separate_columns
#check WeylWalk.transfer
#check WeylWalk.zero_iff
#check WeylWalk.indispensable
#check WeylWalk.active_image
#check WeylWalk.visible
#check WeylWalk.supported_lengths
#check WeylWalk.minimum_mask
#check WeylWalk.least_pattern
#check WeylWalk.compression
#check WeylWalk.trim
#check WeylWalk.window_test
#check WeylWalk.sample_iff
#check WeylWalk.least_falls
#check WeylWalk.shortest_unique

#print axioms WeylWalk.dual_dual
#print axioms WeylWalk.target_append
#print axioms WeylWalk.gain_append
#print axioms WeylWalk.alive_cons
#print axioms WeylWalk.alive_append
#print axioms WeylWalk.agree_live
#print axioms WeylWalk.agree_dead
#print axioms WeylWalk.act_append
#print axioms WeylWalk.dual_act
#print axioms WeylWalk.swap_same
#print axioms WeylWalk.raise_zero
#print axioms WeylWalk.raise_apply
#print axioms WeylWalk.lower_apply
#print axioms WeylWalk.hit_basis
#print axioms WeylWalk.word_basis
#print axioms WeylWalk.raise_kills
#print axioms WeylWalk.raise_nil
#print axioms WeylWalk.lower_kills
#print axioms WeylWalk.lower_nil
#print axioms WeylWalk.commute_shift
#print axioms WeylWalk.necessary
#print axioms WeylWalk.commute_right
#print axioms WeylWalk.commute_left
#print axioms WeylWalk.step_column
#print axioms WeylWalk.word_column
#print axioms WeylWalk.separate_columns
#print axioms WeylWalk.sufficient
#print axioms WeylWalk.quotient_iff
#print axioms WeylWalk.dual_iff
#print axioms WeylWalk.rel_comm
#print axioms WeylWalk.rel_up
#print axioms WeylWalk.rel_down
#print axioms WeylWalk.transfer
#print axioms WeylWalk.presented
#print axioms WeylWalk.word_tests
#print axioms WeylWalk.dual_tests
#print axioms WeylWalk.extrema
#print axioms WeylWalk.net_append
#print axioms WeylWalk.dip_append
#print axioms WeylWalk.rise_append
#print axioms WeylWalk.live_target
#print axioms WeylWalk.live_up
#print axioms WeylWalk.live_down
#print axioms WeylWalk.corridor
#print axioms WeylWalk.active_iff
#print axioms WeylWalk.same_support
#print axioms WeylWalk.visible
#print axioms WeylWalk.cost_bound
#print axioms WeylWalk.parity
#print axioms WeylWalk.no_movement
#print axioms WeylWalk.up_shape
#print axioms WeylWalk.down_shape
#print axioms WeylWalk.route_data
#print axioms WeylWalk.pad
#print axioms WeylWalk.lengths
#print axioms WeylWalk.target_up
#print axioms WeylWalk.live_ups
#print axioms WeylWalk.pred_residue
#print axioms WeylWalk.live_downs
#print axioms WeylWalk.kill
#print axioms WeylWalk.act_down
#print axioms WeylWalk.zero_iff
#print axioms WeylWalk.isolate_iff
#print axioms WeylWalk.indispensable
#print axioms WeylWalk.active_image
#print axioms WeylWalk.length_net
#print axioms WeylWalk.forbidden_card
#print axioms WeylWalk.hits_residue
#print axioms WeylWalk.excluded_iff
#print axioms WeylWalk.excluded_card
#print axioms WeylWalk.minimum_mask
#print axioms WeylWalk.output_displacement
#print axioms WeylWalk.trap_net
#print axioms WeylWalk.weave_net
#print axioms WeylWalk.weave_length
#print axioms WeylWalk.trap_live
#print axioms WeylWalk.trap_append
#print axioms WeylWalk.match_level
#print axioms WeylWalk.weave_live
#print axioms WeylWalk.sweep_live
#print axioms WeylWalk.pattern_data
#print axioms WeylWalk.least_pattern
#print axioms WeylWalk.amplitude_degree
#print axioms WeylWalk.amplitude_eval
#print axioms WeylWalk.interpolate
#print axioms WeylWalk.equal_gain
#print axioms WeylWalk.gain_test
#print axioms WeylWalk.compression
#print axioms WeylWalk.barrier
#print axioms WeylWalk.cross
#print axioms WeylWalk.live_gain
#print axioms WeylWalk.window_iff
#print axioms WeylWalk.window_card
#print axioms WeylWalk.trim
#print axioms WeylWalk.trim_gain
#print axioms WeylWalk.window_test
#print axioms WeylWalk.hold_data
#print axioms WeylWalk.pattern_falls
#print axioms WeylWalk.build
#print axioms WeylWalk.enough
#print axioms WeylWalk.sample_iff
#print axioms WeylWalk.least_falls
#print axioms WeylWalk.shortest_unique
#print axioms WeylWalk.classify
#print axioms WeylWalk.supported_lengths
#print axioms WeylWalk.act_up
#print axioms WeylWalk.source_difference
#print axioms WeylWalk.source_separated
#print axioms WeylWalk.motivating_pair
