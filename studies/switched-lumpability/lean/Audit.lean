import Main

/- Model, mathematical statements and dependencies. -/

#print Lump.Chain
#print Lump.blend
#print Lump.kernel
#print Lump.gate
#print Lump.Strict
#print Lump.Trace
#print Lump.predict
#print Lump.word
#print Lump.Can
#print Lump.legal
#print Lump.Indistinguishable
#print Lump.hit
#print Lump.Lumpable
#print Lump.mass
#print Lump.mean
#print Lump.residual
#print Lump.gram
#print Lump.energy
#print Lump.defect
#print Lump.sample
#print Lump.Separates
#print Lump.Bound
#print Lump.Vec
#print Lump.Site
#print Lump.dot
#print Lump.hide
#print Lump.mark
#print Lump.shape
#print Lump.pairVec
#print Lump.perturb
#print Lump.entry
#print Lump.Interior
#print Lump.model
#print Lump.factor
#print Lump.profile
#print Lump.Coeff
#print Lump.lift
#print Lump.evolve
#print Lump.first
#print Lump.weights
#print Lump.Stable
#print Lump.Probe
#print Lump.valid
#print Lump.U
#print Lump.V
#print Lump.minor
#print Lump.area
#print Lump.readAt
#print Lump.Three
#print Lump.square
#print Lump.rising
#print Lump.falling
#print Lump.fullRate
#print Lump.upRate
#print Lump.downRate
#print Lump.benchmark

#check Lump.sum_blend
#check Lump.blend_swap
#check Lump.kernel_nonneg
#check Lump.kernel_row
#check Lump.reverse
#check Lump.stationary
#check Lump.forward
#check Lump.complement
#check Lump.mass_pos
#check Lump.center
#check Lump.start
#check Lump.pair
#check Lump.backward
#check Lump.covariance
#check Lump.observable
#check Lump.detect
#check Lump.residual_zero
#check Lump.energy_zero
#check Lump.sample_sub
#check Lump.sample_sum
#check Lump.hit_blend
#check Lump.res_blend
#check Lump.evaluate
#check Lump.difference
#check Lump.recover
#check Lump.stable
#check Lump.hide_sum
#check Lump.shape_sum
#check Lump.hide_blend
#check Lump.dot_blend
#check Lump.stochastic
#check Lump.transpose
#check Lump.small
#check Lump.switched
#check Lump.signal
#check Lump.flat
#check Lump.hidden
#check Lump.model_defect
#check Lump.model_energy
#check Lump.apply_mask
#check Lump.prediction
#check Lump.output
#check Lump.weights_eq
#check Lump.all_words
#check Lump.split_gram
#check Lump.realize
#check Lump.sample_neg
#check Lump.missed
#check Lump.invisible
#check Lump.identification
#check Lump.obstruction
#check Lump.stability
#check Lump.affine
#check Lump.witness_probe
#check Lump.triangle
#check Lump.compression
#check Lump.compressed_iff
#check Lump.bounded_iff
#check Lump.triple
#check Lump.corners
#check Lump.full_bound
#check Lump.up_bound
#check Lump.down_bound
#check Lump.dual
#check Lump.prod_lower
#check Lump.full_lower
#check Lump.up_bracket
#check Lump.up_lower
#check Lump.down_lower
#check Lump.identified
#check Lump.homogeneous_failure
#check Lump.irreducible
#check Lump.transfer
#check Lump.three_rates

#print axioms Lump.Chain
#print axioms Lump.blend
#print axioms Lump.kernel
#print axioms Lump.gate
#print axioms Lump.Strict
#print axioms Lump.Trace
#print axioms Lump.predict
#print axioms Lump.word
#print axioms Lump.Can
#print axioms Lump.legal
#print axioms Lump.Indistinguishable
#print axioms Lump.hit
#print axioms Lump.Lumpable
#print axioms Lump.mass
#print axioms Lump.mean
#print axioms Lump.residual
#print axioms Lump.gram
#print axioms Lump.energy
#print axioms Lump.defect
#print axioms Lump.sample
#print axioms Lump.Separates
#print axioms Lump.Bound
#print axioms Lump.Vec
#print axioms Lump.Site
#print axioms Lump.dot
#print axioms Lump.hide
#print axioms Lump.mark
#print axioms Lump.shape
#print axioms Lump.pairVec
#print axioms Lump.perturb
#print axioms Lump.entry
#print axioms Lump.Interior
#print axioms Lump.model
#print axioms Lump.factor
#print axioms Lump.profile
#print axioms Lump.Coeff
#print axioms Lump.lift
#print axioms Lump.evolve
#print axioms Lump.first
#print axioms Lump.weights
#print axioms Lump.Stable
#print axioms Lump.Probe
#print axioms Lump.valid
#print axioms Lump.U
#print axioms Lump.V
#print axioms Lump.minor
#print axioms Lump.area
#print axioms Lump.readAt
#print axioms Lump.Three
#print axioms Lump.square
#print axioms Lump.rising
#print axioms Lump.falling
#print axioms Lump.fullRate
#print axioms Lump.upRate
#print axioms Lump.downRate
#print axioms Lump.benchmark
#print axioms Lump.sum_blend
#print axioms Lump.blend_swap
#print axioms Lump.kernel_nonneg
#print axioms Lump.kernel_row
#print axioms Lump.reverse
#print axioms Lump.stationary
#print axioms Lump.forward
#print axioms Lump.complement
#print axioms Lump.mass_pos
#print axioms Lump.center
#print axioms Lump.start
#print axioms Lump.pair
#print axioms Lump.backward
#print axioms Lump.covariance
#print axioms Lump.observable
#print axioms Lump.detect
#print axioms Lump.residual_zero
#print axioms Lump.energy_zero
#print axioms Lump.sample_sub
#print axioms Lump.sample_sum
#print axioms Lump.hit_blend
#print axioms Lump.res_blend
#print axioms Lump.evaluate
#print axioms Lump.difference
#print axioms Lump.recover
#print axioms Lump.stable
#print axioms Lump.hide_sum
#print axioms Lump.shape_sum
#print axioms Lump.hide_blend
#print axioms Lump.dot_blend
#print axioms Lump.stochastic
#print axioms Lump.transpose
#print axioms Lump.small
#print axioms Lump.switched
#print axioms Lump.signal
#print axioms Lump.flat
#print axioms Lump.hidden
#print axioms Lump.model_defect
#print axioms Lump.model_energy
#print axioms Lump.apply_mask
#print axioms Lump.prediction
#print axioms Lump.output
#print axioms Lump.weights_eq
#print axioms Lump.all_words
#print axioms Lump.split_gram
#print axioms Lump.realize
#print axioms Lump.sample_neg
#print axioms Lump.missed
#print axioms Lump.invisible
#print axioms Lump.identification
#print axioms Lump.obstruction
#print axioms Lump.stability
#print axioms Lump.affine
#print axioms Lump.witness_probe
#print axioms Lump.triangle
#print axioms Lump.compression
#print axioms Lump.compressed_iff
#print axioms Lump.bounded_iff
#print axioms Lump.triple
#print axioms Lump.corners
#print axioms Lump.full_bound
#print axioms Lump.up_bound
#print axioms Lump.down_bound
#print axioms Lump.dual
#print axioms Lump.prod_lower
#print axioms Lump.full_lower
#print axioms Lump.up_bracket
#print axioms Lump.up_lower
#print axioms Lump.down_lower
#print axioms Lump.identified
#print axioms Lump.homogeneous_failure
#print axioms Lump.irreducible
#print axioms Lump.transfer
#print axioms Lump.three_rates
