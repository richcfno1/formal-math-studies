import Main

/- Model, mathematical statements and dependencies. -/

#print WaveGain.cmp
#print WaveGain.Ends
#print WaveGain.Arc
#print WaveGain.Rules
#print WaveGain.join
#print WaveGain.satisfies
#print WaveGain.Box
#print WaveGain.Loops
#print WaveGain.Ceiling
#print WaveGain.pivot
#print WaveGain.sweep
#print WaveGain.fill
#print WaveGain.Partial
#print WaveGain.lower
#print WaveGain.upper
#print WaveGain.Assign
#print WaveGain.Path
#print WaveGain.Consistent
#print WaveGain.Capped
#print WaveGain.close
#print WaveGain.levels
#print WaveGain.peak
#print WaveGain.OpenTop
#print WaveGain.Plus
#print WaveGain.Minus
#print WaveGain.Cone
#print WaveGain.Frame
#print WaveGain.cylinder
#print WaveGain.Medium
#print WaveGain.temporal
#print WaveGain.spatial
#print WaveGain.Solves
#print WaveGain.Wave
#print WaveGain.Row
#print WaveGain.viable
#print WaveGain.obey
#print WaveGain.convertRow
#print WaveGain.Tag
#print WaveGain.sign
#print WaveGain.signs
#print WaveGain.field
#print WaveGain.plusRow
#print WaveGain.minusRow
#print WaveGain.rows
#print WaveGain.Local
#print WaveGain.edges
#print WaveGain.Realized
#print WaveGain.AtRange
#print WaveGain.Pass
#print WaveGain.Candidate
#print WaveGain.Silent
#print WaveGain.Observable
#print WaveGain.Dynamic
#print WaveGain.Fails
#print WaveGain.signsToTest
#print WaveGain.Frontier
#print WaveGain.Time
#print WaveGain.Point
#print WaveGain.clock
#print WaveGain.t0
#print WaveGain.t1
#print WaveGain.t2
#print WaveGain.t3
#print WaveGain.active
#print WaveGain.demo
#print WaveGain.opposite
#print WaveGain.sensors
#print WaveGain.pilot

#check WaveGain.cmp_refl
#check WaveGain.cmp_open
#check WaveGain.cmp_trans
#check WaveGain.cmp_mul
#check WaveGain.cmp_div
#check WaveGain.bracket
#check WaveGain.pivot_mem
#check WaveGain.pivot_sub
#check WaveGain.sweep_sub
#check WaveGain.compose
#check WaveGain.sweep_ok
#check WaveGain.check_loops
#check WaveGain.check_ceiling
#check WaveGain.interleave
#check WaveGain.extend
#check WaveGain.reconstruct
#check WaveGain.elimination
#check WaveGain.path_ok
#check WaveGain.path_of_sweep
#check WaveGain.decide_box
#check WaveGain.path_test
#check WaveGain.one_le_peak
#check WaveGain.le_peak
#check WaveGain.sharp
#check WaveGain.loop_criterion
#check WaveGain.cone_necessary
#check WaveGain.adjust
#check WaveGain.cone_sufficient
#check WaveGain.subtract
#check WaveGain.compatible
#check WaveGain.cross
#check WaveGain.row_iff
#check WaveGain.plus_row
#check WaveGain.minus_row
#check WaveGain.mask_field
#check WaveGain.field_zero
#check WaveGain.cone_field
#check WaveGain.mask_rows
#check WaveGain.factorization
#check WaveGain.range_test
#check WaveGain.realization
#check WaveGain.cycles
#check WaveGain.silence
#check WaveGain.split_sign
#check WaveGain.sensor_test
#check WaveGain.scale_wave
#check WaveGain.normalized
#check WaveGain.field_abs
#check WaveGain.failures
#check WaveGain.min_frontier
#check WaveGain.unique_frontier
#check WaveGain.other
#check WaveGain.slice
#check WaveGain.equations
#check WaveGain.live_pair
#check WaveGain.ratio
#check WaveGain.unavoidable
#check WaveGain.pilot_silent
#check WaveGain.pilot_dynamic
#check WaveGain.pilot_wave
#check WaveGain.sharp_cylinder
#check WaveGain.Path.one
#check WaveGain.Path.step

#print axioms WaveGain.cmp
#print axioms WaveGain.Ends
#print axioms WaveGain.Arc
#print axioms WaveGain.Rules
#print axioms WaveGain.join
#print axioms WaveGain.satisfies
#print axioms WaveGain.Box
#print axioms WaveGain.Loops
#print axioms WaveGain.Ceiling
#print axioms WaveGain.pivot
#print axioms WaveGain.sweep
#print axioms WaveGain.fill
#print axioms WaveGain.Partial
#print axioms WaveGain.lower
#print axioms WaveGain.upper
#print axioms WaveGain.Assign
#print axioms WaveGain.Path
#print axioms WaveGain.Consistent
#print axioms WaveGain.Capped
#print axioms WaveGain.close
#print axioms WaveGain.levels
#print axioms WaveGain.peak
#print axioms WaveGain.OpenTop
#print axioms WaveGain.Plus
#print axioms WaveGain.Minus
#print axioms WaveGain.Cone
#print axioms WaveGain.Frame
#print axioms WaveGain.cylinder
#print axioms WaveGain.Medium
#print axioms WaveGain.temporal
#print axioms WaveGain.spatial
#print axioms WaveGain.Solves
#print axioms WaveGain.Wave
#print axioms WaveGain.Row
#print axioms WaveGain.viable
#print axioms WaveGain.obey
#print axioms WaveGain.convertRow
#print axioms WaveGain.Tag
#print axioms WaveGain.sign
#print axioms WaveGain.signs
#print axioms WaveGain.field
#print axioms WaveGain.plusRow
#print axioms WaveGain.minusRow
#print axioms WaveGain.rows
#print axioms WaveGain.Local
#print axioms WaveGain.edges
#print axioms WaveGain.Realized
#print axioms WaveGain.AtRange
#print axioms WaveGain.Pass
#print axioms WaveGain.Candidate
#print axioms WaveGain.Silent
#print axioms WaveGain.Observable
#print axioms WaveGain.Dynamic
#print axioms WaveGain.Fails
#print axioms WaveGain.signsToTest
#print axioms WaveGain.Frontier
#print axioms WaveGain.Time
#print axioms WaveGain.Point
#print axioms WaveGain.clock
#print axioms WaveGain.t0
#print axioms WaveGain.t1
#print axioms WaveGain.t2
#print axioms WaveGain.t3
#print axioms WaveGain.active
#print axioms WaveGain.demo
#print axioms WaveGain.opposite
#print axioms WaveGain.sensors
#print axioms WaveGain.pilot
#print axioms WaveGain.cmp_refl
#print axioms WaveGain.cmp_open
#print axioms WaveGain.cmp_trans
#print axioms WaveGain.cmp_mul
#print axioms WaveGain.cmp_div
#print axioms WaveGain.bracket
#print axioms WaveGain.pivot_mem
#print axioms WaveGain.pivot_sub
#print axioms WaveGain.sweep_sub
#print axioms WaveGain.compose
#print axioms WaveGain.sweep_ok
#print axioms WaveGain.check_loops
#print axioms WaveGain.check_ceiling
#print axioms WaveGain.interleave
#print axioms WaveGain.extend
#print axioms WaveGain.reconstruct
#print axioms WaveGain.elimination
#print axioms WaveGain.path_ok
#print axioms WaveGain.path_of_sweep
#print axioms WaveGain.decide_box
#print axioms WaveGain.path_test
#print axioms WaveGain.one_le_peak
#print axioms WaveGain.le_peak
#print axioms WaveGain.sharp
#print axioms WaveGain.loop_criterion
#print axioms WaveGain.cone_necessary
#print axioms WaveGain.adjust
#print axioms WaveGain.cone_sufficient
#print axioms WaveGain.subtract
#print axioms WaveGain.compatible
#print axioms WaveGain.cross
#print axioms WaveGain.row_iff
#print axioms WaveGain.plus_row
#print axioms WaveGain.minus_row
#print axioms WaveGain.mask_field
#print axioms WaveGain.field_zero
#print axioms WaveGain.cone_field
#print axioms WaveGain.mask_rows
#print axioms WaveGain.factorization
#print axioms WaveGain.range_test
#print axioms WaveGain.realization
#print axioms WaveGain.cycles
#print axioms WaveGain.silence
#print axioms WaveGain.split_sign
#print axioms WaveGain.sensor_test
#print axioms WaveGain.scale_wave
#print axioms WaveGain.normalized
#print axioms WaveGain.field_abs
#print axioms WaveGain.failures
#print axioms WaveGain.min_frontier
#print axioms WaveGain.unique_frontier
#print axioms WaveGain.other
#print axioms WaveGain.slice
#print axioms WaveGain.equations
#print axioms WaveGain.live_pair
#print axioms WaveGain.ratio
#print axioms WaveGain.unavoidable
#print axioms WaveGain.pilot_silent
#print axioms WaveGain.pilot_dynamic
#print axioms WaveGain.pilot_wave
#print axioms WaveGain.sharp_cylinder
#print axioms WaveGain.Path.one
#print axioms WaveGain.Path.step
