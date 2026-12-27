import Main

/-! Mathematical definitions, principal statements and dependencies. -/

#print Response.Record
#print Response.Model
#print Response.observe
#print Response.run
#print Response.answer
#print Response.nullPorts
#print Response.outSpace
#print Response.pivot
#print Response.portCost
#print Response.tight
#print Response.covered
#print Response.compress
#print Response.barH
#print Response.barG
#print Response.barRow
#print Response.barCol
#print Response.State
#print Response.project
#print Response.build
#print Response.grow
#print Response.tower
#print Response.possible
#print Response.errorSpace
#print Response.certified
#print Response.identified
#print Response.freeWord
#print Response.adjust
#print Response.expand
#print Response.chain
#print Response.passes
#print Response.VectorAt
#print Response.shift
#print Response.levels
#print Response.dir
#print Response.delayed
#print Response.directError
#print Response.shiftError
#print Response.inError
#print Response.outError
#print Response.Trace
#print Response.defects
#print Response.Pair
#print Response.Wire
#print Response.leftWire
#print Response.rightWire
#print Response.input
#print Response.output
#print Response.close
#print Response.ScalarData
#print Response.scalarModel
#print Response.scalarRecord
#print Response.perturb
#print Response.stateValue
#print Response.extreme
#print Response.order

#check Response.least_dimension
#check Response.tight_iff
#check Response.order_iff
#check Response.decision
#check Response.response_dichotomy
#check Response.identified_iff
#check Response.first_failure
#check Response.global_decision
#check Response.shorter_horizon
#check Response.flag
#check Response.last_step_iff
#check Response.delay_example
#check Response.transfer
#check Response.has_defects
#check Response.stability
#check Response.comparable
#check Response.wire_minima
#check Response.wire_defects
#check Response.exact_error
#check Response.scalar_observed
#check Response.scalar_bound
#check Response.scalar_sharp

#print axioms Response.input_bound
#print axioms Response.output_bound
#print axioms Response.pivot_decomposition
#print axioms Response.covered_dimension
#print axioms Response.dimension_bound
#print axioms Response.tight_iff
#print axioms Response.tight_covered
#print axioms Response.project_onto
#print axioms Response.build_fits
#print axioms Response.build_covered
#print axioms Response.build_tight
#print axioms Response.attain
#print axioms Response.tower_mono
#print axioms Response.grow_step
#print axioms Response.tower_run
#print axioms Response.tower_le
#print axioms Response.included
#print axioms Response.possible_le
#print axioms Response.tower_fixed
#print axioms Response.stabilizes
#print axioms Response.finite_test
#print axioms Response.align
#print axioms Response.transport
#print axioms Response.determined
#print axioms Response.run_adjust
#print axioms Response.free_output
#print axioms Response.free_input
#print axioms Response.obstruction
#print axioms Response.chain_mono
#print axioms Response.pull_back
#print axioms Response.maps_grow
#print axioms Response.test_image
#print axioms Response.data_lift
#print axioms Response.decision
#print axioms Response.identified_iff
#print axioms Response.first_failure
#print axioms Response.global_decision
#print axioms Response.subordinate
#print axioms Response.closed_range
#print axioms Response.step_must_grow
#print axioms Response.flag
#print axioms Response.last_growth
#print axioms Response.last_step_iff
#print axioms Response.dir_ne
#print axioms Response.levels_zero
#print axioms Response.levels_succ
#print axioms Response.levels_one
#print axioms Response.shift_range
#print axioms Response.delayed_rank
#print axioms Response.delayed_chain
#print axioms Response.delayed_test
#print axioms Response.delay_example
#print axioms Response.trace_sum
#print axioms Response.transfer
#print axioms Response.factor
#print axioms Response.exists_trace
#print axioms Response.has_defects
#print axioms Response.list_bound
#print axioms Response.stability
#print axioms Response.wire_trace
#print axioms Response.wire_defects
#print axioms Response.exact_error
#print axioms Response.full_probes
#print axioms Response.full_minimum
#print axioms Response.wire_minima
#print axioms Response.close_symm
#print axioms Response.one_sided
#print axioms Response.close_mul
#print axioms Response.close_pivot
#print axioms Response.scalar_observed
#print axioms Response.state_step
#print axioms Response.scalar_bound
#print axioms Response.extreme_value
#print axioms Response.scalar_sharp
#print axioms Response.least_dimension
#print axioms Response.order_iff
#print axioms Response.response_dichotomy
#print axioms Response.shorter_horizon
#print axioms Response.comparable
