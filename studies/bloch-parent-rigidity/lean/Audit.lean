import Main

/-! Core definitions, main statements and dependencies of every theorem. -/

#print JointReadout.I
#print JointReadout.Table
#print JointReadout.Chart
#print JointReadout.split
#print JointReadout.contrast
#print JointReadout.vertices
#print JointReadout.Parent
#print JointReadout.Good
#print JointReadout.table
#print JointReadout.symmetric
#print JointReadout.Fits
#print JointReadout.Prob
#print JointReadout.mean
#print JointReadout.score
#print JointReadout.Contact
#print JointReadout.cost
#print JointReadout.spread
#print JointReadout.dimmed
#print JointReadout.ray
#print JointReadout.Tight
#print JointReadout.loss
#print JointReadout.Bloch
#print JointReadout.e₁
#print JointReadout.e₂
#print JointReadout.pt
#print JointReadout.equal
#print JointReadout.weak
#print JointReadout.strong
#print JointReadout.edge
#print JointReadout.full
#print JointReadout.weakMove
#print JointReadout.strongMove
#print JointReadout.Outcomes
#print JointReadout.positiveOnBall
#print JointReadout.fold
#print JointReadout.expand
#print JointReadout.mass
#print JointReadout.Observes
#print JointReadout.corr
#print JointReadout.Calibrated

#check JointReadout.test
#check JointReadout.unique
#check JointReadout.missing
#check JointReadout.observed_rate
#check JointReadout.effects_iff
#check JointReadout.observed_rigidity
#check JointReadout.balls
#check JointReadout.certificate
#check JointReadout.visibility
#check JointReadout.maximum
#check JointReadout.recover
#check JointReadout.zero_contact
#check JointReadout.alternative
#check JointReadout.radial_iff
#check JointReadout.free_t
#check JointReadout.rigidity
#check JointReadout.pinned_rigidity
#check JointReadout.center_drift
#check JointReadout.loss_budget
#check JointReadout.strict_rate
#check JointReadout.fourth_rate
#check JointReadout.edge_sharp
#check JointReadout.interior_sharp

-- Readout
#print axioms JointReadout.vertices_contrast
#print axioms JointReadout.contrast_eq
#print axioms JointReadout.into_parent
#print axioms JointReadout.from_parent
#print axioms JointReadout.table_injective
#print axioms JointReadout.split_norm
#print axioms JointReadout.fits
#print axioms JointReadout.centered
#print axioms JointReadout.balls

-- Certificate
#print axioms JointReadout.parallel_axis
#print axioms JointReadout.dual_gap
#print axioms JointReadout.prob_compact
#print axioms JointReadout.maximum
#print axioms JointReadout.move_score
#print axioms JointReadout.recover
#print axioms JointReadout.certificate

-- Boundary
#print axioms JointReadout.contact_zero
#print axioms JointReadout.single_center
#print axioms JointReadout.zero_contact
#print axioms JointReadout.alternative
#print axioms JointReadout.scale_score
#print axioms JointReadout.cost_pos
#print axioms JointReadout.visibility

-- Rays
#print axioms JointReadout.projection
#print axioms JointReadout.split_range
#print axioms JointReadout.ray_sq
#print axioms JointReadout.ray_error
#print axioms JointReadout.ray_unit
#print axioms JointReadout.ray_normal
#print axioms JointReadout.along_ray
#print axioms JointReadout.radial_iff

-- Rigidity
#print axioms JointReadout.small_split
#print axioms JointReadout.free_t
#print axioms JointReadout.parent_unique_iff
#print axioms JointReadout.no_t
#print axioms JointReadout.rigidity

-- Pinned
#print axioms JointReadout.pinned
#print axioms JointReadout.zero_on_surface
#print axioms JointReadout.pinned_rigidity

-- Noise
#print axioms JointReadout.center_drift
#print axioms JointReadout.loss_nonneg
#print axioms JointReadout.loss_formula
#print axioms JointReadout.loss_budget
#print axioms JointReadout.four_sq
#print axioms JointReadout.imbalance
#print axioms JointReadout.strict_rate

-- Rates
#print axioms JointReadout.mass_le_one
#print axioms JointReadout.cost_le_one
#print axioms JointReadout.total_loss
#print axioms JointReadout.fourth_rate
#print axioms JointReadout.unique_rate

-- Plane
#print axioms JointReadout.pt_sq
#print axioms JointReadout.pt_norm
#print axioms JointReadout.normalized
#print axioms JointReadout.positive
#print axioms JointReadout.disk_test
#print axioms JointReadout.weak_tight
#print axioms JointReadout.strong_tight
#print axioms JointReadout.weak_contact
#print axioms JointReadout.strong_contact
#print axioms JointReadout.weak_unbalanced
#print axioms JointReadout.strong_unbalanced

-- Sharp
#print axioms JointReadout.weak_proof
#print axioms JointReadout.strong_proof
#print axioms JointReadout.edge_sharp
#print axioms JointReadout.interior_sharp

-- Effects
#print axioms JointReadout.ball_iff
#print axioms JointReadout.fold_expand
#print axioms JointReadout.expand_fold
#print axioms JointReadout.expand_mass
#print axioms JointReadout.effects_iff
#print axioms JointReadout.fold_parent
#print axioms JointReadout.observed_rigidity

-- Main
#print axioms JointReadout.eq_mass
#print axioms JointReadout.calibrated_iff
#print axioms JointReadout.test
#print axioms JointReadout.unique
#print axioms JointReadout.missing
#print axioms JointReadout.observed_rate
