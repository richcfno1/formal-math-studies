import Main

/-! Definition and proof dependency audit. -/

#print Memory.Bank
#print Memory.Bank.step
#print Memory.Bank.run
#print Memory.Bank.seated
#print Memory.Bank.regular
#print Memory.Bank.Tube
#print Memory.Bank.hull
#print Memory.Bank.consistent
#print Memory.Bank.tighten
#print Memory.Bank.Tube.good
#print Memory.Bank.Tube.done
#print Memory.Bank.Tube.first
#print Memory.Bank.Tube.high
#print Memory.Bank.Tube.low
#print Memory.Bank.Tube.Program
#print Memory.Traces
#print Memory.Bank.Tube.ahead
#print Memory.Toll
#print Memory.Toll.cost
#print Memory.Toll.length
#print Memory.Toll.upward
#print Memory.Toll.reverse
#print Memory.travel
#print Memory.Clock.Slot
#print Memory.Clock.allows
#print Memory.Clock.Legal
#print Memory.Clock.budget
#print Memory.Clock.Pack
#print Memory.Clock.advance
#print Memory.Clock.pending
#print Memory.Clock.drive
#print Memory.feasible
#print Memory.Grid.whole
#print Memory.Grid.snap
#print Memory.Grid.lattice
#print Memory.Grid.mass
#print Memory.Grid.inside
#print Memory.Grid.Rule
#print Memory.Grid.flat
#print Memory.Grid.combine
#print Memory.Grid.join
#print Memory.Grid.Setup
#print Memory.Grid.Setup.ok
#print Memory.Grid.Setup.score
#print Memory.Grid.Setup.alphabet
#print Memory.Grid.Setup.words
#print Memory.Grid.Setup.candidates
#print Memory.Grid.Setup.samples
#print Memory.Grid.Setup.best
#print Memory.Grid.Setup.response
#print Memory.Grid.Setup.contrast
#print Memory.Grid.Setup.short
#print Memory.Witness.one
#print Memory.Witness.interval
#print Memory.Witness.ladder
#print Memory.Witness.zig
#print Memory.Witness.exactTube
#print Memory.Witness.behind
#print Memory.Witness.pair
#print Memory.Witness.roundTrip

#check Memory.Bank.interpolate
#check Memory.Bank.step_regular
#check Memory.Bank.tighten_iff
#check Memory.Bank.Tube.produce
#check Memory.Bank.writable
#check Memory.Bank.Tube.compulsory
#check Memory.Traces.confined
#check Memory.Toll.optimal
#check Memory.Bank.Tube.unique
#check Memory.Bank.Tube.all_costs
#check Memory.Bank.detour
#check Memory.Bank.shadow
#check Memory.Bank.Tube.error_bound
#check Memory.Bank.Tube.rigid
#check Memory.Clock.necessary
#check Memory.Clock.earliest
#check Memory.Clock.deadline
#check Memory.Clock.causal
#check Memory.Clock.tracks
#check Memory.Bank.Tube.universal
#check Memory.Bank.Tube.test
#check Memory.Bank.feasible_iff
#check Memory.Grid.run
#check Memory.Grid.prescribed
#check Memory.Grid.moment
#check Memory.Grid.mean_travel
#check Memory.Grid.Setup.mean_score
#check Memory.Grid.Setup.maximum
#check Memory.Grid.Setup.face_iff
#check Memory.Grid.Setup.no_hidden_ties
#check Memory.Grid.Setup.discriminate
#check Memory.Grid.Setup.same_outputs
#check Memory.Grid.Setup.short_test
#check Memory.Witness.sharp_stability
#check Memory.Witness.sharp_count
#check Memory.Witness.hard_budget

#print axioms Memory.Bank.nil
#print axioms Memory.Bank.cons
#print axioms Memory.Bank.append
#print axioms Memory.Bank.seat
#print axioms Memory.Bank.resting
#print axioms Memory.Bank.ascent
#print axioms Memory.Bank.descent
#print axioms Memory.Bank.interpolate
#print axioms Memory.Bank.step_regular
#print axioms Memory.Bank.run_regular
#print axioms Memory.Bank.flip
#print axioms Memory.Bank.basic
#print axioms Memory.Bank.major
#print axioms Memory.Bank.hull_regular
#print axioms Memory.Bank.least
#print axioms Memory.Bank.necessity
#print axioms Memory.Bank.tight
#print axioms Memory.Bank.tighten_iff
#print axioms Memory.Bank.Tube.good_iff
#print axioms Memory.Bank.Tube.cone
#print axioms Memory.Bank.Tube.above
#print axioms Memory.Bank.Tube.below
#print axioms Memory.Bank.Tube.inner_up
#print axioms Memory.Bank.Tube.inner_down
#print axioms Memory.Bank.Tube.outer_up
#print axioms Memory.Bank.Tube.outer_down
#print axioms Memory.Bank.Tube.writes
#print axioms Memory.Bank.Tube.produce
#print axioms Memory.Bank.Tube.equal
#print axioms Memory.Bank.Tube.past_up
#print axioms Memory.Bank.Tube.past_down
#print axioms Memory.Bank.Tube.force_up
#print axioms Memory.Bank.Tube.force_down
#print axioms Memory.Bank.Tube.coupled
#print axioms Memory.Bank.Tube.compulsory
#print axioms Memory.Bank.writable
#print axioms Memory.Traces.count
#print axioms Memory.Traces.confined
#print axioms Memory.Traces.peel
#print axioms Memory.Traces.equal_length
#print axioms Memory.Toll.nonneg
#print axioms Memory.Toll.through
#print axioms Memory.Toll.optimal
#print axioms Memory.travel_nil
#print axioms Memory.travel_cons
#print axioms Memory.direct
#print axioms Memory.Bank.Tube.unique
#print axioms Memory.Bank.Tube.all_costs
#print axioms Memory.split_trip
#print axioms Memory.endpoint
#print axioms Memory.short_detour
#print axioms Memory.Bank.order_bound
#print axioms Memory.Bank.nonexpansive
#print axioms Memory.Bank.detour
#print axioms Memory.Bank.drift
#print axioms Memory.Bank.shadow
#print axioms Memory.Bank.Tube.error_bound
#print axioms Memory.Bank.Tube.rigid
#print axioms Memory.Clock.totals
#print axioms Memory.Clock.extra
#print axioms Memory.Clock.cut
#print axioms Memory.Clock.necessary
#print axioms Memory.Clock.holds
#print axioms Memory.Clock.legal_step
#print axioms Memory.Clock.between
#print axioms Memory.Clock.split_pack
#print axioms Memory.Clock.unused
#print axioms Memory.Clock.complete_iff
#print axioms Memory.Clock.residual
#print axioms Memory.Clock.join_budget
#print axioms Memory.Clock.earliest
#print axioms Memory.Clock.deadline
#print axioms Memory.Clock.legal
#print axioms Memory.Clock.causal
#print axioms Memory.Clock.tracks
#print axioms Memory.Clock.script
#print axioms Memory.Bank.Tube.universal
#print axioms Memory.Bank.Tube.test
#print axioms Memory.Bank.feasible_iff
#print axioms Memory.Grid.integral
#print axioms Memory.Grid.monotone
#print axioms Memory.Grid.translate
#print axioms Memory.Grid.subtract
#print axioms Memory.Grid.fixed
#print axioms Memory.Grid.commute
#print axioms Memory.Grid.propagate
#print axioms Memory.Grid.run
#print axioms Memory.Grid.legal
#print axioms Memory.Grid.disjoint
#print axioms Memory.Grid.combine_sum
#print axioms Memory.Grid.available
#print axioms Memory.Grid.prescribed
#print axioms Memory.Grid.moment
#print axioms Memory.Grid.absolute
#print axioms Memory.Grid.mean_travel
#print axioms Memory.Grid.Setup.rounded
#print axioms Memory.Grid.Setup.mean_score
#print axioms Memory.Grid.Setup.length_ok
#print axioms Memory.Grid.Setup.in_words
#print axioms Memory.Grid.Setup.letters
#print axioms Memory.Grid.Setup.candidate
#print axioms Memory.Grid.Setup.exact
#print axioms Memory.Grid.Setup.rounded_better
#print axioms Memory.Grid.Setup.maximum
#print axioms Memory.Grid.Setup.valid
#print axioms Memory.Grid.Setup.integral_word
#print axioms Memory.Grid.Setup.face
#print axioms Memory.Grid.Setup.face_iff
#print axioms Memory.Grid.Setup.no_hidden_ties
#print axioms Memory.Grid.Setup.dual_score
#print axioms Memory.Grid.Setup.discriminate
#print axioms Memory.Grid.Setup.same_outputs
#print axioms Memory.Grid.Setup.end_grid
#print axioms Memory.Grid.Setup.whole_program
#print axioms Memory.Grid.Setup.cost_preserved
#print axioms Memory.Grid.Setup.compression
#print axioms Memory.Grid.Setup.short_test
#print axioms Memory.Witness.sharp_stability
#print axioms Memory.Witness.fractional
#print axioms Memory.Witness.compatible
#print axioms Memory.Witness.previous
#print axioms Memory.Witness.peel
#print axioms Memory.Witness.steps
#print axioms Memory.Witness.sharp_count
#print axioms Memory.Witness.zero_readout
#print axioms Memory.Witness.hard_budget
