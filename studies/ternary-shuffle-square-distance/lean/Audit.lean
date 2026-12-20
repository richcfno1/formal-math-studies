import Masks
import Codes
import Slots
import Sync
import Chain
import Faults
import Regular
import Sparse
import Packing
import Records
import Decode
import Ample
import Runs
import TwinsDef
import Collapse
import Bridge
import Distance
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Twins
#print Twins.Word
#print Twins.Copies
#print Twins.lengths
#print Twins.best
#print Twins.distance
#print Twins.worst
#print Twins.Sublinear
#print Twins.SelfMatch
#print Twins.pigment
#print Twins.slot
#print Twins.color
#print Twins.Chain
#print Twins.degree
#print Twins.Input
#print Twins.Record
#check Twins.copies_bound
#check Twins.best_attained
#check Twins.shortest
#check Twins.code_exists
#check Twins.sync
#check Twins.sparse
#check Twins.hard_inputs
#check Twins.bridge
#check Twins.word_lower
#check Twins.worst_bound
#check Twins.linear_from
#check Twins.linear
#check Twins.worst_upper
#check Twins.theta
#check Twins.problem41_false
#print axioms Twins.ordered_eq
#print axioms Twins.paint_at
#print axioms Twins.paint_unique
#print axioms Twins.mask_count
#print axioms Twins.holes_card
#print axioms Twins.recover_bits
#print axioms Twins.mask_bound
#print axioms Twins.code_exists
#print axioms Twins.slot_mod
#print axioms Twins.slot_bit
#print axioms Twins.anchor_eq
#print axioms Twins.move_ok
#print axioms Twins.palette
#print axioms Twins.sync
#print axioms Twins.adj_color
#print axioms Twins.anchor_jump
#print axioms Twins.anchor_stop
#print axioms Twins.anchor_before
#print axioms Twins.live_more
#print axioms Twins.forward
#print axioms Twins.backward
#print axioms Twins.Chain.xr
#print axioms Twins.Chain.spacing
#print axioms Twins.Chain.lower
#print axioms Twins.Chain.size
#print axioms Twins.Regular.identify
#print axioms Twins.Regular.next
#print axioms Twins.Regular.prev
#print axioms Twins.Regular.isolated
#print axioms Twins.Chain.real
#print axioms Twins.Chain.start
#print axioms Twins.Chain.last
#print axioms Twins.Chain.progress
#print axioms Twins.Chain.zone_count
#print axioms Twins.Chain.fault_count
#print axioms Twins.Chain.perfect
#print axioms Twins.Chain.bracket
#print axioms Twins.Chain.hit
#print axioms Twins.Chain.regular
#print axioms Twins.Regular.later
#print axioms Twins.Regular.ordered
#print axioms Twins.regular_trace
#print axioms Twins.sparse
#print axioms Twins.bits_eq
#print axioms Twins.shifted_sub
#print axioms Twins.shifted_mono
#print axioms Twins.shifted_card
#print axioms Twins.shifted_eq
#print axioms Twins.packed_eq
#print axioms Twins.weight_eq
#print axioms Twins.alone_even
#print axioms Twins.Record.omitted
#print axioms Twins.Record.away
#print axioms Twins.Record.short
#print axioms Twins.Record.bounds
#print axioms Twins.Record.width
#print axioms Twins.Record.where_omitted
#print axioms Twins.Record.retrieve
#print axioms Twins.Record.same_degree
#print axioms Twins.unpack
#print axioms Twins.insufficient
#print axioms Twins.room
#print axioms Twins.hard_inputs
#print axioms Twins.start_succ
#print axioms Twins.start_mono
#print axioms Twins.start_bound
#print axioms Twins.run_exists
#print axioms Twins.tidy
#print axioms Twins.split_counts
#print axioms Twins.compress
#print axioms Twins.count_index
#print axioms Twins.trim_eq
#print axioms Twins.edge_le
#print axioms Twins.bridge
#print axioms Twins.word_lower
#print axioms Twins.copies_zero
#print axioms Twins.copies_bound
#print axioms Twins.best_attained
#print axioms Twins.shortest
#print axioms Twins.worst_upper
#print axioms Twins.worst_bound
#print axioms Twins.linear_from
#print axioms Twins.linear
#print axioms Twins.theta
#print axioms Twins.problem41_false

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Masks", "Codes", "Slots", "Sync", "Chain", "Faults", "Regular", "Sparse", "Packing", "Records", "Decode", "Ample", "Runs", "TwinsDef", "Collapse", "Bridge", "Distance", "Twins"]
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
