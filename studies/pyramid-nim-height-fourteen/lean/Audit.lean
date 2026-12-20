import Play
import Rank
import Parallel
import Load
import Board
import Mask
import Data
import Sweep
import Certificate
import Lines
import Sound
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Result
#print Pyramid.Arc
#print Pyramid.Legal
#print Pyramid.Move
#print Pyramid.Source
#print Pyramid.Strip
#print Pyramid.options
#print Pyramid.mex
#print Pyramid.grundy
#print Pyramid.tri
#print Pyramid.sides
#print Pyramid.Conjecture1
#print Pyramid.Conjecture3
#print Pyramid.rank
#print Pyramid.Good
#print Pyramid.board
#print Pyramid.Trace
#print Pyramid.reaches
#print Pyramid.shift
#print Pyramid.loop
#print Pyramid.pre
#print Pyramid.Check
#check Pyramid.move_iff
#check Pyramid.valid_iff
#check Pyramid.pre_iff
#check Pyramid.move_code
#check Pyramid.is_layer
#check Pyramid.upper_step
#check Pyramid.classified
#check Pyramid.all_layers
#check Pyramid.board_one
#check Pyramid.board_two
#check Pyramid.witness_one
#check Pyramid.witness_two
#check Pyramid.not_first_clause
#check Pyramid.not_second_clause
#check Pyramid.refute1
#check Pyramid.refute3
#print axioms Pyramid.rank_bound
#print axioms Pyramid.rank_le
#print axioms Pyramid.rank_eq
#print axioms Pyramid.rank_sub
#print axioms Pyramid.peak_size
#print axioms Pyramid.cut_test
#print axioms Pyramid.cut_rank
#print axioms Pyramid.valid_iff
#print axioms Pyramid.bits_iff
#print axioms Pyramid.shift_iff
#print axioms Pyramid.sweep_first
#print axioms Pyramid.sweep_second
#print axioms Pyramid.pre_iff
#print axioms Pyramid.trace_lt
#print axioms Pyramid.arc_level
#print axioms Pyramid.path_level
#print axioms Pyramid.head_source
#print axioms Pyramid.delete_cons
#print axioms Pyramid.to_strip
#print axioms Pyramid.Strip.path
#print axioms Pyramid.move_iff
#print axioms Pyramid.Move.sub
#print axioms Pyramid.mem_options
#print axioms Pyramid.excluded
#print axioms Pyramid.grundy_eq
#print axioms Pyramid.grundy_ne
#print axioms Pyramid.option_of_lt
#print axioms Pyramid.mem_tri
#print axioms Pyramid.mem_board
#print axioms Pyramid.col_bounds
#print axioms Pyramid.lower_right
#print axioms Pyramid.lower_left
#print axioms Pyramid.corner_of_source
#print axioms Pyramid.source_of_corner
#print axioms Pyramid.erase_corner
#print axioms Pyramid.erase_source
#print axioms Pyramid.valid_erase
#print axioms Pyramid.exists_source
#print axioms Pyramid.heading_arc
#print axioms Pyramid.Line.strip
#print axioms Pyramid.Line.source
#print axioms Pyramid.no_turn
#print axioms Pyramid.straight
#print axioms Pyramid.start_bounds
#print axioms Pyramid.start_idx
#print axioms Pyramid.start_step
#print axioms Pyramid.trace_of_line
#print axioms Pyramid.trace_rank
#print axioms Pyramid.valid_next
#print axioms Pyramid.heading_after
#print axioms Pyramid.line_of_trace
#print axioms Pyramid.move_code
#print axioms Pyramid.upper_zero
#print axioms Pyramid.xor_and
#print axioms Pyramid.is_layer
#print axioms Pyramid.upper_step
#print axioms Pyramid.assemble
#print axioms Pyramid.reverseCheck0
#print axioms Pyramid.forwardCheck0
#print axioms Pyramid.reverseCheck1
#print axioms Pyramid.forwardCheck1
#print axioms Pyramid.reverseCheck2
#print axioms Pyramid.forwardCheck2
#print axioms Pyramid.reverseCheck3
#print axioms Pyramid.forwardCheck3
#print axioms Pyramid.reverseCheck4
#print axioms Pyramid.forwardCheck4
#print axioms Pyramid.reverseCheck5
#print axioms Pyramid.forwardCheck5
#print axioms Pyramid.reverseCheck6
#print axioms Pyramid.forwardCheck6
#print axioms Pyramid.reverseCheck7
#print axioms Pyramid.forwardCheck7
#print axioms Pyramid.reverseCheck8
#print axioms Pyramid.forwardCheck8
#print axioms Pyramid.reverseCheck9
#print axioms Pyramid.forwardCheck9
#print axioms Pyramid.reverseCheck10
#print axioms Pyramid.forwardCheck10
#print axioms Pyramid.checked0
#print axioms Pyramid.checked1
#print axioms Pyramid.checked2
#print axioms Pyramid.checked3
#print axioms Pyramid.checked4
#print axioms Pyramid.checked5
#print axioms Pyramid.checked6
#print axioms Pyramid.checked7
#print axioms Pyramid.checked8
#print axioms Pyramid.checked9
#print axioms Pyramid.checked10
#print axioms Pyramid.classified
#print axioms Pyramid.witnessBits
#print axioms Pyramid.otherBits
#print axioms Pyramid.one_removed
#print axioms Pyramid.rem_upper
#print axioms Pyramid.all_layers
#print axioms Pyramid.layer_ten
#print axioms Pyramid.board_one
#print axioms Pyramid.board_two
#print axioms Pyramid.witness_one
#print axioms Pyramid.witness_two
#print axioms Pyramid.not_first_clause
#print axioms Pyramid.not_second_clause
#print axioms Pyramid.refute1
#print axioms Pyramid.refute3

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Play", "Rank", "Parallel", "Load", "Board", "Mask", "Data", "Sweep", "Certificate", "Lines", "Sound", "Result"]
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
