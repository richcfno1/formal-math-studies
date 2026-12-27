import Main

/-! Core definitions, main statements and dependencies of every theorem. -/

#print MomentPath.Law
#print MomentPath.Kernel
#print MomentPath.Covers
#print MomentPath.Dist
#print MomentPath.point
#print MomentPath.run
#print MomentPath.Valid
#print MomentPath.Link
#print MomentPath.sq
#print MomentPath.hinge
#print MomentPath.Dominates
#print MomentPath.room
#print MomentPath.liftCost
#print MomentPath.cost
#print MomentPath.Gate
#print MomentPath.branch
#print MomentPath.spread
#print MomentPath.poly
#print MomentPath.cutoff
#print MomentPath.share
#print MomentPath.nextLaw
#print MomentPath.Pass
#print MomentPath.History
#print MomentPath.Reach
#print MomentPath.Accept
#print MomentPath.output
#print MomentPath.raised
#print MomentPath.floorMoment
#print MomentPath.weight
#print MomentPath.Radii
#print MomentPath.origin
#print MomentPath.firstLaw
#print MomentPath.secondLaw
#print MomentPath.jointLaw

#check MomentPath.consistency
#check MomentPath.centered
#check MomentPath.universal
#check MomentPath.next_interval
#check MomentPath.pair_obstruction
#check MomentPath.greedy
#check MomentPath.sound
#check MomentPath.suffix
#check MomentPath.witness
#check MomentPath.rigidity
#check MomentPath.unique_root
#check MomentPath.cutoff_spec
#check MomentPath.update
#check MomentPath.one_step
#check MomentPath.pass_iff_gate
#check MomentPath.water_level
#check MomentPath.sharp_interval
#check MomentPath.poly_bound
#check MomentPath.minimal
#check MomentPath.squared_gap
#check MomentPath.linear_support
#check MomentPath.reach_dist

-- Base
#print axioms MomentPath.point_dist
#print axioms MomentPath.stay
#print axioms MomentPath.Dist.mono
#print axioms MomentPath.Dist.eq
#print axioms MomentPath.scale
#print axioms MomentPath.plus
#print axioms MomentPath.minus
#print axioms MomentPath.Dist.const
#print axioms MomentPath.Dist.restrict
#print axioms MomentPath.run_eval
#print axioms MomentPath.run_dist
#print axioms MomentPath.Link.dist
#print axioms MomentPath.mean_preserved

-- Potentials
#print axioms MomentPath.Dom_trans
#print axioms MomentPath.hinge_zero
#print axioms MomentPath.Dominates.second
#print axioms MomentPath.second_le
#print axioms MomentPath.first_le
#print axioms MomentPath.first_jensen
#print axioms MomentPath.hinge_jensen
#print axioms MomentPath.Link.first
#print axioms MomentPath.Link.dominates
#print axioms MomentPath.supporting
#print axioms MomentPath.tangent
#print axioms MomentPath.squared_gap

-- Curve
#print axioms MomentPath.cost_start
#print axioms MomentPath.cost_finish
#print axioms MomentPath.cost_continuous
#print axioms MomentPath.root_exists
#print axioms MomentPath.cost_secant
#print axioms MomentPath.unique_root

-- Gate
#print axioms MomentPath.gate_of_comparison
#print axioms MomentPath.Gate.lower
#print axioms MomentPath.budget_identity
#print axioms MomentPath.capacity

-- Kernel
#print axioms MomentPath.branch_eval
#print axioms MomentPath.branch_valid
#print axioms MomentPath.spread_valid
#print axioms MomentPath.spread_abs
#print axioms MomentPath.spread_sq
#print axioms MomentPath.spread_high
#print axioms MomentPath.spread_moments

-- Envelope
#print axioms MomentPath.poly_contact
#print axioms MomentPath.poly_bound
#print axioms MomentPath.poly_expect
#print axioms MomentPath.spread_contact
#print axioms MomentPath.keep_high
#print axioms MomentPath.minimal

-- Update
#print axioms MomentPath.cutoff_spec
#print axioms MomentPath.pass_of_gate
#print axioms MomentPath.share_spec
#print axioms MomentPath.update
#print axioms MomentPath.pass_iff_gate
#print axioms MomentPath.next_minimal
#print axioms MomentPath.one_step

-- Trace
#print axioms MomentPath.sound
#print axioms MomentPath.greedy
#print axioms MomentPath.consistency
#print axioms MomentPath.reach_dist
#print axioms MomentPath.accept_append
#print axioms MomentPath.suffix

-- Support
#print axioms MomentPath.spread_cover
#print axioms MomentPath.next_cover
#print axioms MomentPath.linear_support
#print axioms MomentPath.witness
#print axioms MomentPath.certify

-- Range
#print axioms MomentPath.water_level
#print axioms MomentPath.raised_identity
#print axioms MomentPath.raised_bound
#print axioms MomentPath.sharp_interval

-- Identify
#print axioms MomentPath.radii_both
#print axioms MomentPath.magnitude_sum
#print axioms MomentPath.radius_gap
#print axioms MomentPath.positive_identified

-- Pairs
#print axioms MomentPath.origin_dist
#print axioms MomentPath.at_zero
#print axioms MomentPath.first_step
#print axioms MomentPath.first_eval
#print axioms MomentPath.first_dist
#print axioms MomentPath.second_step
#print axioms MomentPath.second_eval
#print axioms MomentPath.second_dist
#print axioms MomentPath.joint_step
#print axioms MomentPath.joint_eval
#print axioms MomentPath.joint_dist
#print axioms MomentPath.first_third
#print axioms MomentPath.second_third
#print axioms MomentPath.fails

-- Main
#print axioms MomentPath.rigidity
#print axioms MomentPath.universal
#print axioms MomentPath.next_interval
#print axioms MomentPath.centered
#print axioms MomentPath.pair_obstruction
