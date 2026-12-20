import Stack
import Orientation
import Prefix
import Outer
import Twin
import Distance
import Records
import Ends
import Turning
import Obstructions
import Equality
import Routes
import Lower
import Machine
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
#print MonoStack.Word
#print MonoStack.Asc
#print MonoStack.Desc
#print MonoStack.Mono
#print MonoStack.Small
#print MonoStack.Large
#print MonoStack.Endpt
#print MonoStack.First
#print MonoStack.Last
#print MonoStack.Lead
#print MonoStack.Tail
#print MonoStack.Admissible
#print MonoStack.Fits
#print MonoStack.trim
#print MonoStack.scan
#print MonoStack.run
#print MonoStack.t
#print MonoStack.neg
#print MonoStack.Twin
#print MonoStack.pass
#print MonoStack.Time
#print MonoStack.Slow
#print MonoStack.Equivalent
#print MonoStack.Record
#print MonoStack.records
#print MonoStack.countR
#print MonoStack.fuel
#print MonoStack.Sharp
#print MonoStack.Solved
#print MonoStack.limit
#print MonoStack.Machine
#print MonoStack.StackRule
#print MonoStack.identity
#print MonoStack.Sn
#print MonoStack.FirstHit
#print MonoStack.times
#check MonoStack.admissible_iff
#check MonoStack.fits_iff
#check MonoStack.valid_machine
#check MonoStack.machine_iff
#check MonoStack.iterate_pass
#check MonoStack.record_step
#check MonoStack.solve
#check MonoStack.upper_mono
#check MonoStack.slow_odd
#check MonoStack.slow_even
#check MonoStack.lower_exists
#check MonoStack.total_bound
#check MonoStack.attained
#check MonoStack.journal
#check MonoStack.conjecture_4_1
#print axioms MonoStack.mono_cons
#print axioms MonoStack.mono_length
#print axioms MonoStack.mono_reverse
#print axioms MonoStack.admissible_iff
#print axioms MonoStack.fits_iff
#print axioms MonoStack.run_empty
#print axioms MonoStack.run_cons
#print axioms MonoStack.push
#print axioms MonoStack.pop
#print axioms MonoStack.t_cons
#print axioms MonoStack.scan_append
#print axioms MonoStack.run_append
#print axioms MonoStack.trim_eq
#print axioms MonoStack.run_perm
#print axioms MonoStack.t_perm
#print axioms MonoStack.t_length
#print axioms MonoStack.neg_cons
#print axioms MonoStack.neg_nil
#print axioms MonoStack.neg_neg
#print axioms MonoStack.neg_length
#print axioms MonoStack.neg_append
#print axioms MonoStack.neg_reverse
#print axioms MonoStack.mem_neg
#print axioms MonoStack.nodup_neg
#print axioms MonoStack.asc_neg
#print axioms MonoStack.desc_neg
#print axioms MonoStack.mono_neg
#print axioms MonoStack.small_neg
#print axioms MonoStack.large_neg
#print axioms MonoStack.endpt_neg
#print axioms MonoStack.lead_flip
#print axioms MonoStack.tail_flip
#print axioms MonoStack.lead_neg
#print axioms MonoStack.tail_neg
#print axioms MonoStack.fits_neg
#print axioms MonoStack.trim_neg
#print axioms MonoStack.scan_neg
#print axioms MonoStack.run_neg
#print axioms MonoStack.t_neg
#print axioms MonoStack.small_cons
#print axioms MonoStack.large_cons
#print axioms MonoStack.small_append
#print axioms MonoStack.large_append
#print axioms MonoStack.mono_push
#print axioms MonoStack.mono_fits
#print axioms MonoStack.mono_tail
#print axioms MonoStack.mono_input
#print axioms MonoStack.prefix_mono
#print axioms MonoStack.t_mono
#print axioms MonoStack.trim_fits
#print axioms MonoStack.trim_last
#print axioms MonoStack.scan_last
#print axioms MonoStack.t_last
#print axioms MonoStack.scan_mono
#print axioms MonoStack.trim_mono
#print axioms MonoStack.stack_prefix
#print axioms MonoStack.last_mem
#print axioms MonoStack.last_uniq
#print axioms MonoStack.last_cons
#print axioms MonoStack.mem_of_trim
#print axioms MonoStack.not_top
#print axioms MonoStack.peel_top
#print axioms MonoStack.peel_bottom
#print axioms MonoStack.barrier
#print axioms MonoStack.nonempty_trim
#print axioms MonoStack.large_trim
#print axioms MonoStack.mono_last_max
#print axioms MonoStack.last_maximal
#print axioms MonoStack.y_not_mem
#print axioms MonoStack.twin_mono
#print axioms MonoStack.large_scan
#print axioms MonoStack.scan_ne
#print axioms MonoStack.twin_nonfirst
#print axioms MonoStack.twin_step
#print axioms MonoStack.pass_zero
#print axioms MonoStack.pass_step
#print axioms MonoStack.pass_succ
#print axioms MonoStack.pass_perm
#print axioms MonoStack.pass_neg
#print axioms MonoStack.time_neg
#print axioms MonoStack.time_zero
#print axioms MonoStack.time_step
#print axioms MonoStack.time_unique
#print axioms MonoStack.mono_split
#print axioms MonoStack.twin_order
#print axioms MonoStack.twin_iter
#print axioms MonoStack.equiv_neg
#print axioms MonoStack.equiv_time
#print axioms MonoStack.equiv_slow
#print axioms MonoStack.slow_step
#print axioms MonoStack.slow_twin
#print axioms MonoStack.maximal_split
#print axioms MonoStack.tail_perm
#print axioms MonoStack.contract_max
#print axioms MonoStack.contract
#print axioms MonoStack.record_mem
#print axioms MonoStack.record_neg
#print axioms MonoStack.record_end
#print axioms MonoStack.record_last
#print axioms MonoStack.record_head
#print axioms MonoStack.record_cut
#print axioms MonoStack.middle_preserved
#print axioms MonoStack.record_step
#print axioms MonoStack.mem_records
#print axioms MonoStack.count_le
#print axioms MonoStack.count_neg
#print axioms MonoStack.count_step
#print axioms MonoStack.passive_gain
#print axioms MonoStack.count_cut
#print axioms MonoStack.record_two
#print axioms MonoStack.split_two
#print axioms MonoStack.count_two
#print axioms MonoStack.min_end
#print axioms MonoStack.min_penult
#print axioms MonoStack.min_stack
#print axioms MonoStack.last_stack_len
#print axioms MonoStack.maximal_suffix
#print axioms MonoStack.pivot_unique
#print axioms MonoStack.tail_prev_max
#print axioms MonoStack.tail_prev
#print axioms MonoStack.trim_stays
#print axioms MonoStack.scan_stays
#print axioms MonoStack.no_pop_prefix
#print axioms MonoStack.first_of_last
#print axioms MonoStack.last_turn
#print axioms MonoStack.run_sorted
#print axioms MonoStack.valley
#print axioms MonoStack.head_low
#print axioms MonoStack.tail_min
#print axioms MonoStack.obstruct_active_max
#print axioms MonoStack.obstruct_passive_max
#print axioms MonoStack.obstruct_active
#print axioms MonoStack.obstruct_passive
#print axioms MonoStack.passive_tail
#print axioms MonoStack.passive_sharp
#print axioms MonoStack.active_sharp
#print axioms MonoStack.fuel_ge
#print axioms MonoStack.active_solution
#print axioms MonoStack.solve
#print axioms MonoStack.upper_mono
#print axioms MonoStack.flush
#print axioms MonoStack.flush_rev
#print axioms MonoStack.turn_down
#print axioms MonoStack.turn_up
#print axioms MonoStack.run_change
#print axioms MonoStack.run_change_rev
#print axioms MonoStack.run_up
#print axioms MonoStack.run_down
#print axioms MonoStack.asc_wrap
#print axioms MonoStack.small_weaken
#print axioms MonoStack.large_weaken
#print axioms MonoStack.route1
#print axioms MonoStack.route2
#print axioms MonoStack.route3
#print axioms MonoStack.route4
#print axioms MonoStack.interior_head
#print axioms MonoStack.not_three
#print axioms MonoStack.not_four
#print axioms MonoStack.slow_cycle
#print axioms MonoStack.slow_start
#print axioms MonoStack.split_mid
#print axioms MonoStack.slow_odd
#print axioms MonoStack.even_path
#print axioms MonoStack.slow_even
#print axioms MonoStack.lower_exists
#print axioms MonoStack.valid_machine
#print axioms MonoStack.unique_machine
#print axioms MonoStack.machine_iff
#print axioms MonoStack.t_rule
#print axioms MonoStack.iterate_pass
#print axioms MonoStack.identity_asc
#print axioms MonoStack.identity_length
#print axioms MonoStack.id_of_asc
#print axioms MonoStack.sn_length
#print axioms MonoStack.sn_nodup
#print axioms MonoStack.at_next
#print axioms MonoStack.total_bound
#print axioms MonoStack.exact_hit
#print axioms MonoStack.attained
#print axioms MonoStack.journal
#print axioms MonoStack.conjecture_4_1

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Stack", "Orientation", "Prefix", "Outer", "Twin", "Distance", "Records", "Ends", "Turning", "Obstructions", "Equality", "Routes", "Lower", "Machine", "Journal"]
  let env ← getEnv
  let mut visited := 0
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if mod.toString ∈ mods then
      visited := visited+1
      let names := env.header.moduleData[idx]!.constNames
      let mut thms := 0
      let mut priv := 0
      let mut axioms : NameSet := {}
      for n in names do
        let some c := env.find? n | throwError "missing declaration {n}"
        if c.isTheorem then
          thms := thms + 1
          if isPrivateName n then priv := priv + 1
        for ax in (← collectAxioms n) do
          unless ax == ``Classical.choice || ax == ``propext || ax == ``Quot.sound do
            throwError "unexpected dependency {ax} in {n}"
          axioms := axioms.insert ax
      IO.println s!"CHECK {mod} {names.size} {thms} {priv} {axioms.toList}"
  unless visited == mods.length do throwError "did not visit every module"
