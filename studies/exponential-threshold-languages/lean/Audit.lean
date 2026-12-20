import Circular.GridSignal
import Circular.GridSpec
import Circular.Uniform.Core
import Circular.Uniform.Mask
import Growth.FiniteWords
import Intermediate.Lengths
import Circular.GridClock
import Circular.GridSlots
import Circular.Uniform.Cert
import Growth.Statement
import Circular.GridLoc
import Circular.Uniform.MaskProof
import Circular.GridAdjacent
import Circular.GridAligned
import Circular.GridFar
import Circular.GridNear
import Circular.Uniform.Local
import Circular.GridOff
import Circular.Uniform.Long
import Circular.GridUpper
import Intermediate.Plan
import Growth.Large
import Growth.Choice
import Intermediate.Blocks
import Intermediate.Compression
import Intermediate.Drift
import Intermediate.Sheet
import Intermediate.Local
import Intermediate.PairIndex
import Intermediate.Variable
import Intermediate.Sector
import Intermediate.Data.V10
import Intermediate.Data.V11
import Intermediate.Data.V12
import Intermediate.Data.V13
import Intermediate.Data.V14
import Intermediate.Data.V15
import Intermediate.Data.V16
import Intermediate.Data.V5
import Intermediate.Data.V6
import Intermediate.Data.V7
import Intermediate.Data.V8
import Intermediate.Data.V9
import Intermediate.Offsets
import Intermediate.Separate
import Intermediate.Medium
import Growth.Small
import Intermediate.Data.V17
import Intermediate.Data.V18
import Intermediate.Data.V19
import Intermediate.Data.V20
import Intermediate.Data.V21
import Intermediate.Data.V22
import Intermediate.Data.V23
import Intermediate.Data.V24
import Intermediate.Data.V25
import Intermediate.Data.V26
import Intermediate.Data.V27
import Intermediate.Data.V28
import Intermediate.Data.V29
import Intermediate.Data.V30
import Intermediate.Data.V31
import Intermediate.Data.V32
import Intermediate.Data.V33
import Intermediate.Data.V34
import Intermediate.Data.V35
import Intermediate.Data.V36
import Intermediate.Data.V37
import Intermediate.Data.V38
import Intermediate.Data.V39
import Intermediate.Data.V40
import Intermediate.Data.V41
import Intermediate.Data.V42
import Intermediate.Data.V43
import Intermediate.Data.V44
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Growth
#print Original.Period
#print Original.LeastPeriod
#print Original.Factor
#print Original.LinearFree
#print Growth.endpoint
#print Growth.ThresholdWord
#print Growth.Exponential
#print Growth.Ochem
#print Growth.Scheme
#check Growth.journal
#print axioms Original.least_exists
#print axioms Original.least_unique
#print axioms Original.linear_word_iff
#print axioms Growth.exponential
#print axioms Growth.Choice.encode
#print axioms Growth.Choice.reveal
#print axioms Growth.Small.same_boundaries
#print axioms Growth.Small.usable
#print axioms Growth.Large.extend
#print axioms Growth.Large.read
#print axioms Growth.Large.large
#print axioms Growth.letters
#print axioms Growth.ochem
#print axioms Growth.journal

#check Grid.aligned
#print axioms Grid.aligned

#check Grid.atClock
#print axioms Grid.atClock

#check Grid.bit_bound
#print axioms Grid.bit_bound

#check Grid.col_lt
#print axioms Grid.col_lt

#check Grid.far
#print axioms Grid.far

#check Grid.get_color
#print axioms Grid.get_color

#check Grid.mark_fixed
#print axioms Grid.mark_fixed

#check Grid.mark_info
#print axioms Grid.mark_info

#check Grid.mark_inj
#print axioms Grid.mark_inj

#check Grid.mark_same
#print axioms Grid.mark_same

#check Grid.mark_small
#print axioms Grid.mark_small

#check Grid.near
#print axioms Grid.near

#check Grid.next_match
#print axioms Grid.next_match

#check Grid.no_odd_pair
#print axioms Grid.no_odd_pair

#check Grid.off
#print axioms Grid.off

#check Grid.offset
#print axioms Grid.offset

#check Grid.row_step
#print axioms Grid.row_step

#check Grid.same_row
#print axioms Grid.same_row

#check Grid.shift_col
#print axioms Grid.shift_col

#check Grid.signal_diff
#print axioms Grid.signal_diff

#check Grid.signal_period
#print axioms Grid.signal_period

#check Grid.slot_even
#print axioms Grid.slot_even

#check Grid.slot_odd
#print axioms Grid.slot_odd

#check Grid.slot_range
#print axioms Grid.slot_range

#check Grid.transition
#print axioms Grid.transition

#check Grid.two_rows
#print axioms Grid.two_rows

#check Grid.word_per
#print axioms Grid.word_per

#check Grid.word_small
#print axioms Grid.word_small

#check Growth.Choice.count_mono
#print axioms Growth.Choice.count_mono

#check Growth.Choice.increasing
#print axioms Growth.Choice.increasing

#check Growth.Choice.moves
#print axioms Growth.Choice.moves

#check Growth.Choice.near
#print axioms Growth.Choice.near

#check Growth.Choice.periodic
#print axioms Growth.Choice.periodic

#check Growth.Choice.small
#print axioms Growth.Choice.small

#check Growth.Choice.sparse
#print axioms Growth.Choice.sparse

#check Growth.Large.bit_bound
#print axioms Growth.Large.bit_bound

#check Growth.Large.payload_repeats
#print axioms Growth.Large.payload_repeats

#check Growth.Large.payload_step
#print axioms Growth.Large.payload_step

#check Growth.Large.scheme
#print axioms Growth.Large.scheme

#check Growth.Small.decode
#print axioms Growth.Small.decode

#check Growth.Small.end_le
#print axioms Growth.Small.end_le

#check Growth.Small.local_step
#print axioms Growth.Small.local_step

#check Growth.Small.middle
#print axioms Growth.Small.middle

#check Growth.Small.nearby_step
#print axioms Growth.Small.nearby_step

#check Growth.Small.return_bit
#print axioms Growth.Small.return_bit

#check Growth.Small.small
#print axioms Growth.Small.small

#check Growth.mono
#print axioms Growth.mono

#check Growth.ochem

#check Intermediate.cofinite
#print axioms Intermediate.cofinite

#check Intermediate.interval
#print axioms Intermediate.interval

#check Original.any_turn
#print axioms Original.any_turn

#check Original.circle_length_iff
#print axioms Original.circle_length_iff

#check Original.circular_word_iff
#print axioms Original.circular_word_iff

#check Original.eventually_iff
#print axioms Original.eventually_iff

#check Original.factors
#print axioms Original.factors

#check Original.least_test_iff
#print axioms Original.least_test_iff

#check Original.linear_length_iff
#print axioms Original.linear_length_iff

#check Original.often_iff
#print axioms Original.often_iff

#check Original.pass_iff
#print axioms Original.pass_iff

#check Original.repeat_spec
#print axioms Original.repeat_spec

#check Original.seg_cat
#print axioms Original.seg_cat

#check Original.seg_len
#print axioms Original.seg_len

#check Original.seg_period
#print axioms Original.seg_period

#check Original.split_at
#print axioms Original.split_at

#check Original.turns
#print axioms Original.turns

#check Uniform.Config.Algebra.qpos
#print axioms Uniform.Config.Algebra.qpos

#check Uniform.Config.Algebra.ren_perm
#print axioms Uniform.Config.Algebra.ren_perm

#check Uniform.Config.aligned
#print axioms Uniform.Config.aligned

#check Uniform.Config.base_loop
#print axioms Uniform.Config.base_loop

#check Uniform.Config.clean_base
#print axioms Uniform.Config.clean_base

#check Uniform.Config.clean_expand
#print axioms Uniform.Config.clean_expand

#check Uniform.Config.good_base
#print axioms Uniform.Config.good_base

#check Uniform.Config.good_first
#print axioms Uniform.Config.good_first

#check Uniform.Config.lift_loop
#print axioms Uniform.Config.lift_loop

#check Uniform.Config.long
#print axioms Uniform.Config.long

#check Uniform.Config.next_boundary
#print axioms Uniform.Config.next_boundary

#check Uniform.Config.pack_at
#print axioms Uniform.Config.pack_at

#check Uniform.Config.pair_at
#print axioms Uniform.Config.pair_at

#check Uniform.Config.pair_test
#print axioms Uniform.Config.pair_test

#check Uniform.Config.room
#print axioms Uniform.Config.room

#check Uniform.Config.short
#print axioms Uniform.Config.short

#check Uniform.Config.sliding
#print axioms Uniform.Config.sliding

#check Uniform.Config.sync
#print axioms Uniform.Config.sync

#check Uniform.Config.tag_at
#print axioms Uniform.Config.tag_at

#check Uniform.Config.unlift
#print axioms Uniform.Config.unlift

#check Uniform.Loop.good_of_start
#print axioms Uniform.Loop.good_of_start

#check Uniform.Perm.comp
#print axioms Uniform.Perm.comp

#check Uniform.Plane.next
#print axioms Uniform.Plane.next

#check Uniform.Plane.project
#print axioms Uniform.Plane.project

#check Uniform.Tracks.advance
#print axioms Uniform.Tracks.advance

#check Uniform.Tracks.at_slot
#print axioms Uniform.Tracks.at_slot

#check Uniform.Tracks.equal_bits
#print axioms Uniform.Tracks.equal_bits

#check Uniform.Tracks.equal_states
#print axioms Uniform.Tracks.equal_states

#check Uniform.bit_low
#print axioms Uniform.bit_low

#check Uniform.bit_packed
#print axioms Uniform.bit_packed

#check Uniform.flow_perm
#print axioms Uniform.flow_perm

#check Uniform.mem_binary
#print axioms Uniform.mem_binary

#check Uniform.sample_safe
#print axioms Uniform.sample_safe

#check Uniform.tau_perm
#print axioms Uniform.tau_perm

#check Variable.Kind.size
#print axioms Variable.Kind.size

#check Variable.Plan.at_loc
#print axioms Variable.Plan.at_loc

#check Variable.Plan.interval
#print axioms Variable.Plan.interval

#check Variable.Plan.lt
#print axioms Variable.Plan.lt

#check Variable.Plan.mono
#print axioms Variable.Plan.mono

#check Variable.Plan.unique
#print axioms Variable.Plan.unique

#check Variable.Sheet.safe
#print axioms Variable.Sheet.safe

#check Variable.Table.Checked.cross
#print axioms Variable.Table.Checked.cross

#check Variable.Table.boundary
#print axioms Variable.Table.boundary

#check Variable.Table.check_hit
#print axioms Variable.Table.check_hit

#check Variable.Table.contexts
#print axioms Variable.Table.contexts

#check Variable.Table.drift
#print axioms Variable.Table.drift

#check Variable.Table.drift_hit
#print axioms Variable.Table.drift_hit

#check Variable.Table.emit_at
#print axioms Variable.Table.emit_at

#check Variable.Table.eval
#print axioms Variable.Table.eval

#check Variable.Table.evalS
#print axioms Variable.Table.evalS

#check Variable.Table.follow
#print axioms Variable.Table.follow

#check Variable.Table.getSheet
#print axioms Variable.Table.getSheet

#check Variable.Table.initial
#print axioms Variable.Table.initial

#check Variable.Table.lawV
#print axioms Variable.Table.lawV

#check Variable.Table.long
#print axioms Variable.Table.long

#check Variable.Table.loop
#print axioms Variable.Table.loop

#check Variable.Table.medium
#print axioms Variable.Table.medium

#check Variable.Table.mem
#print axioms Variable.Table.mem

#check Variable.Table.mini_init
#print axioms Variable.Table.mini_init

#check Variable.Table.mini_step
#print axioms Variable.Table.mini_step

#check Variable.Table.move_hit
#print axioms Variable.Table.move_hit

#check Variable.Table.no_three
#print axioms Variable.Table.no_three

#check Variable.Table.offset
#print axioms Variable.Table.offset

#check Variable.Table.one_mark
#print axioms Variable.Table.one_mark

#check Variable.Table.pair
#print axioms Variable.Table.pair

#check Variable.Table.pair_high
#print axioms Variable.Table.pair_high

#check Variable.Table.pair_low
#print axioms Variable.Table.pair_low

#check Variable.Table.proj_perm
#print axioms Variable.Table.proj_perm

#check Variable.Table.project_bit
#print axioms Variable.Table.project_bit

#check Variable.Table.recognize
#print axioms Variable.Table.recognize

#check Variable.Table.separated
#print axioms Variable.Table.separated

#check Variable.Table.shortV
#print axioms Variable.Table.shortV

#check Variable.Table.shorter
#print axioms Variable.Table.shorter

#check Variable.Table.step
#print axioms Variable.Table.step

#check Variable.Table.unliftV
#print axioms Variable.Table.unliftV

#check Variable.V10.ready
#print axioms Variable.V10.ready

#check Variable.V11.ready
#print axioms Variable.V11.ready

#check Variable.V12.ready
#print axioms Variable.V12.ready

#check Variable.V13.ready
#print axioms Variable.V13.ready

#check Variable.V14.ready
#print axioms Variable.V14.ready

#check Variable.V15.ready
#print axioms Variable.V15.ready

#check Variable.V16.ready
#print axioms Variable.V16.ready

#check Variable.V17.ready
#print axioms Variable.V17.ready

#check Variable.V18.ready
#print axioms Variable.V18.ready

#check Variable.V19.ready
#print axioms Variable.V19.ready

#check Variable.V20.ready
#print axioms Variable.V20.ready

#check Variable.V21.ready
#print axioms Variable.V21.ready

#check Variable.V22.ready
#print axioms Variable.V22.ready

#check Variable.V23.ready
#print axioms Variable.V23.ready

#check Variable.V24.ready
#print axioms Variable.V24.ready

#check Variable.V25.ready
#print axioms Variable.V25.ready

#check Variable.V26.ready
#print axioms Variable.V26.ready

#check Variable.V27.ready
#print axioms Variable.V27.ready

#check Variable.V28.ready
#print axioms Variable.V28.ready

#check Variable.V29.ready
#print axioms Variable.V29.ready

#check Variable.V30.ready
#print axioms Variable.V30.ready

#check Variable.V31.ready
#print axioms Variable.V31.ready

#check Variable.V32.ready
#print axioms Variable.V32.ready

#check Variable.V33.ready
#print axioms Variable.V33.ready

#check Variable.V34.ready
#print axioms Variable.V34.ready

#check Variable.V35.ready
#print axioms Variable.V35.ready

#check Variable.V36.ready
#print axioms Variable.V36.ready

#check Variable.V37.ready
#print axioms Variable.V37.ready

#check Variable.V38.ready
#print axioms Variable.V38.ready

#check Variable.V39.ready
#print axioms Variable.V39.ready

#check Variable.V40.ready
#print axioms Variable.V40.ready

#check Variable.V41.ready
#print axioms Variable.V41.ready

#check Variable.V42.ready
#print axioms Variable.V42.ready

#check Variable.V43.ready
#print axioms Variable.V43.ready

#check Variable.V44.ready
#print axioms Variable.V44.ready

#check Variable.V5.ready
#print axioms Variable.V5.ready

#check Variable.V6.ready
#print axioms Variable.V6.ready

#check Variable.V7.ready
#print axioms Variable.V7.ready

#check Variable.V8.ready
#print axioms Variable.V8.ready

#check Variable.V9.ready
#print axioms Variable.V9.ready

#check Variable.blow_bit
#print axioms Variable.blow_bit

#check Variable.pair_index
#print axioms Variable.pair_index

#check Variable.run_hit
#print axioms Variable.run_hit

#check Variable.sector
#print axioms Variable.sector

#check Variable.spread_hit
#print axioms Variable.spread_hit

#check Variable.strip_preserves
#print axioms Variable.strip_preserves

#check Variable.trim_partial
#print axioms Variable.trim_partial

#check Variable.trim_valid
#print axioms Variable.trim_valid

#check Variable.union_hit
#print axioms Variable.union_hit

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Circular.GridSignal", "Circular.GridSpec", "Circular.Uniform.Core", "Circular.Uniform.Mask", "Growth.FiniteWords", "Intermediate.Lengths", "Circular.GridClock", "Circular.GridSlots", "Circular.Uniform.Cert", "Growth.Statement", "Circular.GridLoc", "Circular.Uniform.MaskProof", "Circular.GridAdjacent", "Circular.GridAligned", "Circular.GridFar", "Circular.GridNear", "Circular.Uniform.Local", "Circular.GridOff", "Circular.Uniform.Long", "Circular.GridUpper", "Intermediate.Plan", "Growth.Large", "Growth.Choice", "Intermediate.Blocks", "Intermediate.Compression", "Intermediate.Drift", "Intermediate.Sheet", "Intermediate.Local", "Intermediate.PairIndex", "Intermediate.Variable", "Intermediate.Sector", "Intermediate.Data.V10", "Intermediate.Data.V11", "Intermediate.Data.V12", "Intermediate.Data.V13", "Intermediate.Data.V14", "Intermediate.Data.V15", "Intermediate.Data.V16", "Intermediate.Data.V5", "Intermediate.Data.V6", "Intermediate.Data.V7", "Intermediate.Data.V8", "Intermediate.Data.V9", "Intermediate.Offsets", "Intermediate.Separate", "Intermediate.Medium", "Growth.Small", "Intermediate.Data.V17", "Intermediate.Data.V18", "Intermediate.Data.V19", "Intermediate.Data.V20", "Intermediate.Data.V21", "Intermediate.Data.V22", "Intermediate.Data.V23", "Intermediate.Data.V24", "Intermediate.Data.V25", "Intermediate.Data.V26", "Intermediate.Data.V27", "Intermediate.Data.V28", "Intermediate.Data.V29", "Intermediate.Data.V30", "Intermediate.Data.V31", "Intermediate.Data.V32", "Intermediate.Data.V33", "Intermediate.Data.V34", "Intermediate.Data.V35", "Intermediate.Data.V36", "Intermediate.Data.V37", "Intermediate.Data.V38", "Intermediate.Data.V39", "Intermediate.Data.V40", "Intermediate.Data.V41", "Intermediate.Data.V42", "Intermediate.Data.V43", "Intermediate.Data.V44", "Growth"]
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
