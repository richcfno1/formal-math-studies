import Main

/-! Definitions first, then headline types and the dependencies of every proof. -/

#print Circular.Cmd
#print Circular.Word
#print Circular.step
#print Circular.run
#print Circular.Reset
#print Circular.Robust
#print Circular.liftStep
#print Circular.forward
#print Circular.back
#print Circular.boundary
#print Circular.turns
#print Circular.slots
#print Circular.Ordered
#print Circular.Bounded
#print Circular.cut
#print Circular.tick
#print Circular.hits
#print Circular.Good
#print Circular.shadow
#print Circular.cost
#print Circular.Core
#print Circular.Clean
#print Circular.Pattern
#print Circular.Trace
#print Circular.Lead
#print Circular.rungs
#print Circular.banned
#print Circular.tally
#print Circular.base
#print Circular.room
#print Circular.Fits
#print Circular.Class
#print Circular.wrap
#print Circular.build
#print Circular.binom
#print Circular.slice
#print Circular.through
#print Circular.partialRow
#print Circular.solutions
#print Circular.middle
#print Circular.optimum
#print Circular.label
#print Circular.signature
#print Circular.Ballot
#print Circular.paths
#print Circular.signatures

#check Circular.reset_iff
#check Circular.Robust.turns_lower
#check Circular.Robust.slots_lower
#check Circular.Robust.length_lower
#check Circular.Robust.core
#check Circular.robust_of_pattern
#check Circular.window
#check Circular.short_window
#check Circular.window_sharp
#check Circular.core_sharp
#check Circular.optimum_robust
#check Circular.optimum_length
#check Circular.unique_minimum_states
#check Circular.inflation_iff
#check Circular.next_iff
#check Circular.exact_count
#check Circular.next_count
#check Circular.minimal_slots_iff
#check Circular.signature_iff
#check Circular.signature_count

-- Machine
#print axioms Circular.step_mod
#print axioms Circular.run_mod
#print axioms Circular.last_residue
#print axioms Circular.adjoint_letter
#print axioms Circular.adjoint_word
#print axioms Circular.boundary_period
#print axioms Circular.reset_iff_boundary
#print axioms Circular.ordered_cons
#print axioms Circular.slots_bounded
#print axioms Circular.slots_ordered
#print axioms Circular.length_eq
#print axioms Circular.word_ext
#print axioms Circular.turns_append
#print axioms Circular.cut_slots
#print axioms Circular.expose_turn
#print axioms Circular.drop_slot
#print axioms Circular.expose_slot
#print axioms Circular.back_zero
#print axioms Circular.mod_succ
#print axioms Circular.back_one
#print axioms Circular.reset_iff
#print axioms Circular.Robust.cut_good
#print axioms Circular.Robust.drop_good

-- Ladders
#print axioms Circular.tick_ge
#print axioms Circular.trigger_step
#print axioms Circular.ladder
#print axioms Circular.first_hit
#print axioms Circular.no_hit
#print axioms Circular.trigger_mod
#print axioms Circular.trigger_time
#print axioms Circular.speed
#print axioms Circular.speed_bound
#print axioms Circular.cut_ordered
#print axioms Circular.cut_bounded
#print axioms Circular.shadow_attained
#print axioms Circular.disjoint_triggers
#print axioms Circular.cost_step
#print axioms Circular.shadow_budget
#print axioms Circular.Robust.shadow_lower
#print axioms Circular.Robust.slots_lower
#print axioms Circular.residue_two
#print axioms Circular.shift_two
#print axioms Circular.square_residue
#print axioms Circular.terminal_trigger
#print axioms Circular.cutting_cost
#print axioms Circular.Robust.turns_lower
#print axioms Circular.Robust.length_lower
#print axioms Circular.forced_after_cut
#print axioms Circular.Robust.core
#print axioms Circular.Robust.clean

-- Structure
#print axioms Circular.incur_hit
#print axioms Circular.good_cons
#print axioms Circular.shifted_ladder
#print axioms Circular.clean_cut
#print axioms Circular.late_cut
#print axioms Circular.cut_success
#print axioms Circular.detour
#print axioms Circular.robust_of_pattern
#print axioms Circular.window
#print axioms Circular.Trace.bounds
#print axioms Circular.off_phase
#print axioms Circular.Trace.values
#print axioms Circular.Trace.clean
#print axioms Circular.trace_saturated
#print axioms Circular.Robust.trace
#print axioms Circular.tick_mono
#print axioms Circular.shadow_le_drop
#print axioms Circular.cut_fixed
#print axioms Circular.Trace.shifted
#print axioms Circular.robust_of_trace
#print axioms Circular.frozen
#print axioms Circular.diagonal_before
#print axioms Circular.frozen_suffix
#print axioms Circular.Robust.lead
#print axioms Circular.minimal_slots_iff
#print axioms Circular.short_window

-- Enumerator
#print axioms Circular.rungs_length
#print axioms Circular.rungs_mem
#print axioms Circular.rungs_bounded
#print axioms Circular.core_iff_subset
#print axioms Circular.nodup_map_of_inj
#print axioms Circular.rungs_distinct
#print axioms Circular.rungs_clean
#print axioms Circular.banned_distinct
#print axioms Circular.banned_iff
#print axioms Circular.banned_bounded
#print axioms Circular.tally_full
#print axioms Circular.tally_zero
#print axioms Circular.tally_succ
#print axioms Circular.base_zero
#print axioms Circular.base_full
#print axioms Circular.banned_le
#print axioms Circular.room_succ
#print axioms Circular.room_full
#print axioms Circular.Fits.lower
#print axioms Circular.Fits.extend
#print axioms Circular.Fits.extra
#print axioms Circular.Fits.split
#print axioms Circular.wrap_size
#print axioms Circular.wrap_disjoint
#print axioms Circular.class_succ
#print axioms Circular.replicate_b
#print axioms Circular.class_zero
#print axioms Circular.build_spec
#print axioms Circular.build_distinct

-- Minimum
#print axioms Circular.binom_above
#print axioms Circular.binom_self
#print axioms Circular.binom_one
#print axioms Circular.build_length
#print axioms Circular.build_zero_length
#print axioms Circular.class_full
#print axioms Circular.slice_spec
#print axioms Circular.slice_length
#print axioms Circular.through_spec
#print axioms Circular.through_distinct
#print axioms Circular.through_length
#print axioms Circular.exact_count
#print axioms Circular.next_count
#print axioms Circular.block
#print axioms Circular.middle_profile
#print axioms Circular.optimum_profile
#print axioms Circular.optimum_robust
#print axioms Circular.optimum_length
#print axioms Circular.unique_minimum
#print axioms Circular.unique_minimum_states
#print axioms Circular.sample_three
#print axioms Circular.sample_four

-- Signatures
#print axioms Circular.label_iff
#print axioms Circular.Ballot.bounds
#print axioms Circular.Lead.tail
#print axioms Circular.Lead.cons
#print axioms Circular.Trace.ballot
#print axioms Circular.zero_tail
#print axioms Circular.ballot_trace
#print axioms Circular.signature_iff
#print axioms Circular.realize_label
#print axioms Circular.Ballot.realize
#print axioms Circular.paths_spec
#print axioms Circular.paths_distinct
#print axioms Circular.pascal
#print axioms Circular.binom_swap
#print axioms Circular.paths_length
#print axioms Circular.signatures_spec
#print axioms Circular.signature_count

-- Main
#print axioms Circular.saturated_subset
#print axioms Circular.optimum_slots
#print axioms Circular.embed_slots
#print axioms Circular.turns_sublist
#print axioms Circular.slots_sublist
#print axioms Circular.inflation_iff
#print axioms Circular.one_extra
#print axioms Circular.next_iff
#print axioms Circular.Reset.cons
#print axioms Circular.Robust.cons
#print axioms Circular.window_sharp
#print axioms Circular.shift_head
#print axioms Circular.core_sharp
#print axioms Circular.ordinary_only
#print axioms Circular.second_signature
#print axioms Circular.four_state_count
