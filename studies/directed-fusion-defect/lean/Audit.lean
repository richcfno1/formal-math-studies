import Main

/-! Definition and proof dependency audit. -/

#print Fusion.Graph
#print Fusion.Mass
#print Fusion.Flow
#print Fusion.Graph.box
#print Fusion.Graph.tight
#print Fusion.Graph.greedy
#print Fusion.Graph.lag
#print Fusion.divg
#print Fusion.pair
#print Fusion.Graph.energy
#print Fusion.Graph.slack
#print Fusion.toward
#print Fusion.back
#print Fusion.dual
#print Fusion.bend
#print Fusion.shift
#print Fusion.KKT
#print Fusion.dist2
#print Fusion.objective
#print Fusion.solves
#print Fusion.prox
#print Fusion.below
#print Fusion.above
#print Fusion.term
#print Fusion.contribution
#print Fusion.margin
#print Fusion.stairs
#print Fusion.jump
#print Fusion.respects
#print Fusion.edge
#print Fusion.safe
#print Fusion.stable
#print Fusion.exactPair
#print Fusion.aggregate
#print Fusion.run
#print Fusion.certified
#print Fusion.exactRun
#print Fusion.Scale
#print Fusion.scale
#print Fusion.Vary
#print Fusion.robust
#print Fusion.Band
#print Fusion.Band.admits
#print Fusion.Band.hostile
#print Fusion.Noise
#print Fusion.Noise.near
#print Fusion.Noise.radius
#print Fusion.priority
#print Fusion.loss
#print Fusion.deficit
#print Fusion.observed
#print Fusion.secure
#print Fusion.Window
#print Fusion.Action
#print Fusion.Window.admits
#print Fusion.Draw
#print Fusion.totals
#print Fusion.bounds
#print Fusion.feed
#print Fusion.agrees
#print Fusion.reliable
#print Fusion.preserves
#print Fusion.Example.unitMass
#print Fusion.Example.arc
#print Fusion.Example.complete
#print Fusion.clearance
#print Fusion.inspect

#check Fusion.Graph.slack_zero
#check Fusion.dual_tight
#check Fusion.KKT.growth
#check Fusion.exists_fit
#check Fusion.minimizing
#check Fusion.optimal_flow
#check Fusion.inverse
#check Fusion.converse
#check Fusion.margin_bound
#check Fusion.sharp_margin
#check Fusion.envelope
#check Fusion.respects_iff
#check Fusion.no_cancel
#check Fusion.reversal
#check Fusion.stable_iff
#check Fusion.pair_iff
#check Fusion.suffix
#check Fusion.cascade
#check Fusion.scale_pair
#check Fusion.semigroup_iff
#check Fusion.uniform
#check Fusion.Band.robust_pair
#check Fusion.Noise.sharp
#check Fusion.loss_sum
#check Fusion.sharp_loss
#check Fusion.total_bound
#check Fusion.secure_iff
#check Fusion.sums
#check Fusion.reduction
#check Fusion.Example.masked
#check Fusion.uncertain
#check Fusion.failure

#print axioms Fusion.Graph.greedy_tight
#print axioms Fusion.Graph.lag_pos
#print axioms Fusion.Graph.tight_iff
#print axioms Fusion.parts
#print axioms Fusion.Graph.slack_eq
#print axioms Fusion.Graph.slack_pos
#print axioms Fusion.Graph.slack_zero
#print axioms Fusion.Graph.toward_box
#print axioms Fusion.divg_toward
#print axioms Fusion.expansion
#print axioms Fusion.slope_sign
#print axioms Fusion.dual_tight
#print axioms Fusion.dist_pos
#print axioms Fusion.dist_zero
#print axioms Fusion.identity
#print axioms Fusion.KKT.growth
#print axioms Fusion.KKT.solves
#print axioms Fusion.KKT.only
#print axioms Fusion.exists_fit
#print axioms Fusion.optimal_flow
#print axioms Fusion.optimal
#print axioms Fusion.minimizing
#print axioms Fusion.inverse
#print axioms Fusion.onto
#print axioms Fusion.base
#print axioms Fusion.shift_eq
#print axioms Fusion.converse
#print axioms Fusion.inner_bound
#print axioms Fusion.term_eq_left
#print axioms Fusion.term_eq_right
#print axioms Fusion.contribution_sum
#print axioms Fusion.margin_bound
#print axioms Fusion.stair_ends
#print axioms Fusion.inner_eq
#print axioms Fusion.sharp_margin
#print axioms Fusion.one_side
#print axioms Fusion.realize
#print axioms Fusion.envelope_le
#print axioms Fusion.envelope
#print axioms Fusion.respects_iff
#print axioms Fusion.overlay
#print axioms Fusion.total_flow
#print axioms Fusion.total_energy
#print axioms Fusion.total_slack
#print axioms Fusion.no_cancel
#print axioms Fusion.chain_shift
#print axioms Fusion.joint_iff
#print axioms Fusion.flip_edge
#print axioms Fusion.no_edge
#print axioms Fusion.retain
#print axioms Fusion.crossed
#print axioms Fusion.reversal
#print axioms Fusion.stable_iff
#print axioms Fusion.pair_iff
#print axioms Fusion.graph_ext
#print axioms Fusion.plus_zero
#print axioms Fusion.zero_plus
#print axioms Fusion.lift
#print axioms Fusion.peel
#print axioms Fusion.suffix
#print axioms Fusion.split
#print axioms Fusion.cascade
#print axioms Fusion.three
#print axioms Fusion.scale_zero
#print axioms Fusion.scale_one
#print axioms Fusion.scaled_edge
#print axioms Fusion.scale_term
#print axioms Fusion.min_add
#print axioms Fusion.term_add
#print axioms Fusion.scale_margin
#print axioms Fusion.margin_add
#print axioms Fusion.scale_pair
#print axioms Fusion.semigroup_iff
#print axioms Fusion.erase
#print axioms Fusion.isolate
#print axioms Fusion.trivial_safe
#print axioms Fusion.uniform_safe
#print axioms Fusion.uniform
#print axioms Fusion.Band.member
#print axioms Fusion.Band.term_min
#print axioms Fusion.Band.worst
#print axioms Fusion.Band.robust_pair
#print axioms Fusion.Noise.same
#print axioms Fusion.Noise.tie
#print axioms Fusion.Noise.upper
#print axioms Fusion.Noise.attain
#print axioms Fusion.Noise.sharp
#print axioms Fusion.priority_tight
#print axioms Fusion.tie_loss
#print axioms Fusion.loss_attain
#print axioms Fusion.aligned
#print axioms Fusion.paired
#print axioms Fusion.loss_sum
#print axioms Fusion.loss_bound
#print axioms Fusion.sharp_loss
#print axioms Fusion.total_bound
#print axioms Fusion.secure_iff
#print axioms Fusion.Action.ext
#print axioms Fusion.Window.inhabited
#print axioms Fusion.Window.at_zero
#print axioms Fusion.Window.combine
#print axioms Fusion.Window.cut
#print axioms Fusion.Window.separate
#print axioms Fusion.Draw.legal
#print axioms Fusion.sums
#print axioms Fusion.commute_shift
#print axioms Fusion.thread
#print axioms Fusion.link
#print axioms Fusion.decompose
#print axioms Fusion.recursion
#print axioms Fusion.tail_ok
#print axioms Fusion.reduction
#print axioms Fusion.Example.unsafe_order
#print axioms Fusion.Example.last_safe
#print axioms Fusion.Example.first_safe
#print axioms Fusion.Example.masked
#print axioms Fusion.uncertain
#print axioms Fusion.failure
