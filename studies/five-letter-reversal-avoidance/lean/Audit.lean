import Source
import Layout
import Letters
import Decode
import Gap
import Blocks
import Transfer
import Formula
import Slices
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Family
#print Reversal.Word
#print Reversal.Starts
#print Reversal.Factor
#print Reversal.Occurs
#print Reversal.FiveAvoidable
#print Reversal.Oriented
#print Reversal.Copy
#print Reversal.GapFree
#print Reversal.SquareFree
#print Reversal.bit
#print Reversal.ternary
#print Reversal.Layout
#print Reversal.width
#print Reversal.layout
#print Reversal.slot
#print Reversal.emit
#print Reversal.code
#check Reversal.no_overlap
#check Reversal.source
#check Reversal.at_block
#check Reversal.cut_equal
#check Reversal.mirror_impossible
#check Reversal.decode
#check Reversal.split_shift
#check Reversal.marker
#check Reversal.first_read
#check Reversal.source_square
#check Reversal.transfer
#check Reversal.singleton
#check Reversal.middle_length
#check Reversal.avoidance
#check Reversal.occurrence_of_copy
#check Reversal.avoidance_iff
#check Reversal.converse
#check Reversal.characterization
#check Reversal.layout_width
#check Reversal.ochem_iff
#check Reversal.family
#print axioms Reversal.bit_le
#print axioms Reversal.even_bit
#print axioms Reversal.odd_bit
#print axioms Reversal.even_pair
#print axioms Reversal.no_overlap
#print axioms Reversal.source
#print axioms Reversal.wide
#print axioms Reversal.pos
#print axioms Reversal.at_block
#print axioms Reversal.slot_first
#print axioms Reversal.slot_end
#print axioms Reversal.slot_last
#print axioms Reversal.slot_adj
#print axioms Reversal.slot_wrap
#print axioms Reversal.circle
#print axioms Reversal.cut_equal
#print axioms Reversal.aligned
#print axioms Reversal.same
#print axioms Reversal.linked
#print axioms Reversal.directed
#print axioms Reversal.forward
#print axioms Reversal.mirror_impossible
#print axioms Reversal.missed
#print axioms Reversal.misread
#print axioms Reversal.decode
#print axioms Reversal.residue
#print axioms Reversal.no_close
#print axioms Reversal.split_shift
#print axioms Reversal.local_read
#print axioms Reversal.marker
#print axioms Reversal.first_read
#print axioms Reversal.prefix_read
#print axioms Reversal.source_square
#print axioms Reversal.transfer
#print axioms Reversal.starts_append
#print axioms Reversal.singleton
#print axioms Reversal.middle_length
#print axioms Reversal.avoidance
#print axioms Reversal.piece_length
#print axioms Reversal.piece_start
#print axioms Reversal.divided
#print axioms Reversal.occurrence_of_copy
#print axioms Reversal.avoidance_iff
#print axioms Reversal.converse
#print axioms Reversal.characterization
#print axioms Reversal.layout_width
#print axioms Reversal.ochem_iff
#print axioms Reversal.family

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Source", "Layout", "Letters", "Decode", "Gap", "Blocks", "Transfer", "Formula", "Slices", "Family"]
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
