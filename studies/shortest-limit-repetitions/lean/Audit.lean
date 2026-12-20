import Limit.Cap
import Limit.GridSignal
import Limit.GridSpec
import Limit.Compact
import Limit.Uniform.Core
import Limit.Uniform.Mask
import Limit.GridClock
import Limit.GridSlots
import Limit.Lists
import Limit.Uniform.Cert
import Limit.GridLoc
import Limit.Definition
import Limit.Uniform.C10
import Limit.Uniform.C11
import Limit.Uniform.C12
import Limit.Uniform.C13
import Limit.Uniform.C14
import Limit.Uniform.C15
import Limit.Uniform.C16
import Limit.Uniform.C17
import Limit.Uniform.C18
import Limit.Uniform.C19
import Limit.Uniform.C20
import Limit.Uniform.C21
import Limit.Uniform.C22
import Limit.Uniform.C23
import Limit.Uniform.C24
import Limit.Uniform.C25
import Limit.Uniform.C26
import Limit.Uniform.C5
import Limit.Uniform.C6
import Limit.Uniform.C7
import Limit.Uniform.C8
import Limit.Uniform.C9
import Limit.Uniform.MaskProof
import Limit.GridAdjacent
import Limit.GridAligned
import Limit.GridFar
import Limit.GridNear
import Limit.Uniform.Local
import Limit.GridUpper
import Limit.GridOff
import Limit.Uniform.Long
import Limit.Uniform.Build
import Limit.Uniform
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Limit

#print LimitWords.Stream
#print LimitWords.seg
#print LimitWords.Period
#print LimitWords.LeastPeriod
#print LimitWords.Dejean
#print LimitWords.OnlyShortest
#print LimitWords.Conjecture54
#print LimitWords.cap
#print LimitWords.Safe
#print LimitWords.Circles

#check LimitWords.allowed
#print axioms LimitWords.allowed
#check LimitWords.least_exists
#print axioms LimitWords.least_exists
#check LimitWords.least_unique
#print axioms LimitWords.least_unique
#check LimitWords.seg_period
#print axioms LimitWords.seg_period
#check LimitWords.safe_iff
#print axioms LimitWords.safe_iff
#check LimitWords.attained
#print axioms LimitWords.attained
#check LimitWords.all_letters
#print axioms LimitWords.all_letters
#check LimitWords.compact
#print axioms LimitWords.compact
#check Uniform.sample_safe
#print axioms Uniform.sample_safe
#check Uniform.Config.short
#print axioms Uniform.Config.short
#check Uniform.Config.long
#print axioms Uniform.Config.long
#check Uniform.Config.build
#print axioms Uniform.Config.build
#check Uniform.all_cases
#print axioms Uniform.all_cases
#check Grid.off
#print axioms Grid.off
#check Grid.aligned
#print axioms Grid.aligned
#check Grid.far
#print axioms Grid.far
#check Grid.clocks
#print axioms Grid.clocks
#check Grid.upper
#print axioms Grid.upper
#check LimitWords.circles
#print axioms LimitWords.circles
#check LimitWords.infinite
#print axioms LimitWords.infinite
#check LimitWords.conjecture_5_4
#print axioms LimitWords.conjecture_5_4
#check LimitWords.explicit_result
#print axioms LimitWords.explicit_result

#check Grid.bit_bound
#print axioms Grid.bit_bound

#check Grid.col_lt
#print axioms Grid.col_lt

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

#check LimitWords.Safe.bound
#print axioms LimitWords.Safe.bound

#check LimitWords.cap_le
#print axioms LimitWords.cap_le

#check LimitWords.cap_multiple
#print axioms LimitWords.cap_multiple

#check LimitWords.cap_off
#print axioms LimitWords.cap_off

#check LimitWords.cover
#print axioms LimitWords.cover

#check LimitWords.div_le
#print axioms LimitWords.div_le

#check LimitWords.lower_large
#print axioms LimitWords.lower_large

#check LimitWords.seg_len
#print axioms LimitWords.seg_len

#check LimitWords.within
#print axioms LimitWords.within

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

#check Uniform.Config.next_boundary
#print axioms Uniform.Config.next_boundary

#check Uniform.Config.pack_at
#print axioms Uniform.Config.pack_at

#check Uniform.Config.pair_at
#print axioms Uniform.Config.pair_at

#check Uniform.Config.pair_test
#print axioms Uniform.Config.pair_test

#check Uniform.Config.result
#print axioms Uniform.Config.result

#check Uniform.Config.room
#print axioms Uniform.Config.room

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

#check Uniform.checked10
#print axioms Uniform.checked10

#check Uniform.checked11
#print axioms Uniform.checked11

#check Uniform.checked12
#print axioms Uniform.checked12

#check Uniform.checked13
#print axioms Uniform.checked13

#check Uniform.checked14
#print axioms Uniform.checked14

#check Uniform.checked15
#print axioms Uniform.checked15

#check Uniform.checked16
#print axioms Uniform.checked16

#check Uniform.checked17
#print axioms Uniform.checked17

#check Uniform.checked18
#print axioms Uniform.checked18

#check Uniform.checked19
#print axioms Uniform.checked19

#check Uniform.checked20
#print axioms Uniform.checked20

#check Uniform.checked21
#print axioms Uniform.checked21

#check Uniform.checked22
#print axioms Uniform.checked22

#check Uniform.checked23
#print axioms Uniform.checked23

#check Uniform.checked24
#print axioms Uniform.checked24

#check Uniform.checked25
#print axioms Uniform.checked25

#check Uniform.checked26
#print axioms Uniform.checked26

#check Uniform.checked5
#print axioms Uniform.checked5

#check Uniform.checked6
#print axioms Uniform.checked6

#check Uniform.checked7
#print axioms Uniform.checked7

#check Uniform.checked8
#print axioms Uniform.checked8

#check Uniform.checked9
#print axioms Uniform.checked9

#check Uniform.flow_perm
#print axioms Uniform.flow_perm

#check Uniform.mem_binary
#print axioms Uniform.mem_binary

#check Uniform.tau_perm
#print axioms Uniform.tau_perm

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Limit.Cap", "Limit.GridSignal", "Limit.GridSpec", "Limit.Compact", "Limit.Uniform.Core", "Limit.Uniform.Mask", "Limit.GridClock", "Limit.GridSlots", "Limit.Lists", "Limit.Uniform.Cert", "Limit.GridLoc", "Limit.Definition", "Limit.Uniform.C10", "Limit.Uniform.C11", "Limit.Uniform.C12", "Limit.Uniform.C13", "Limit.Uniform.C14", "Limit.Uniform.C15", "Limit.Uniform.C16", "Limit.Uniform.C17", "Limit.Uniform.C18", "Limit.Uniform.C19", "Limit.Uniform.C20", "Limit.Uniform.C21", "Limit.Uniform.C22", "Limit.Uniform.C23", "Limit.Uniform.C24", "Limit.Uniform.C25", "Limit.Uniform.C26", "Limit.Uniform.C5", "Limit.Uniform.C6", "Limit.Uniform.C7", "Limit.Uniform.C8", "Limit.Uniform.C9", "Limit.Uniform.MaskProof", "Limit.GridAdjacent", "Limit.GridAligned", "Limit.GridFar", "Limit.GridNear", "Limit.Uniform.Local", "Limit.GridUpper", "Limit.GridOff", "Limit.Uniform.Long", "Limit.Uniform.Build", "Limit.Uniform", "Limit"]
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
