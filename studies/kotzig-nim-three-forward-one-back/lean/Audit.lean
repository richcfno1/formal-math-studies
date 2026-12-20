import Tables
import Machine
import Check
import Game
import Sound
import Circle
import Transfer
import Orbit
import Result
import Domain
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Several

#print Backward.Legal
#print Backward.Lost
#print Backward.Gamma
#print Backward.mex
#print Backward.grundy
#check Backward.grundy_spec
#print Backward.View
#print Backward.Reachable
#print Backward.initial
#print Backward.edge
#print Backward.label
#print Backward.scan
#print Backward.output
#print Backward.formula
#print Backward.monitor
#print Backward.jointMove
#print Backward.balanced
#check Backward.correct
#check Backward.openings
#check Backward.all_positions
#check Backward.conjecture418
#check Backward.arbitrary_board
#check Backward.several

#print axioms Backward.read_append
#print axioms Backward.checked000
#print axioms Backward.checked001
#print axioms Backward.checked010
#print axioms Backward.checked011
#print axioms Backward.checked100
#print axioms Backward.checked101
#print axioms Backward.checked110
#print axioms Backward.checked111
#print axioms Backward.every_true
#print axioms Backward.certificates
#print axioms Backward.follows
#print axioms Backward.reach
#print axioms Backward.universal
#print axioms Backward.local_rule
#print axioms Backward.rec_rule
#print axioms Backward.mex_spec
#print axioms Backward.grundy_spec
#print axioms Backward.zero_iff
#print axioms Backward.Shift.len
#print axioms Backward.jump_ne
#print axioms Backward.View.move
#print axioms Backward.View.available
#print axioms Backward.View.after
#print axioms Backward.view_start
#print axioms Backward.decompose
#print axioms Backward.transfer
#print axioms Backward.correct
#print axioms Backward.advance
#print axioms Backward.closed_edges
#print axioms Backward.size_bound
#print axioms Backward.small_table
#print axioms Backward.loop0
#print axioms Backward.loop1
#print axioms Backward.loop
#print axioms Backward.periodic
#print axioms Backward.identity
#print axioms Backward.admissible
#print axioms Backward.beginView
#print axioms Backward.all_positions
#print axioms Backward.forward_open
#print axioms Backward.back_open
#print axioms Backward.opened
#print axioms Backward.openings
#print axioms Backward.conjecture418
#print axioms Backward.monitor_origin
#print axioms Backward.monitor_check
#print axioms Backward.congruent
#print axioms Backward.exact_domain
#print axioms Backward.arbitrary_board
#print axioms Backward.progress
#print axioms Backward.count_split
#print axioms Backward.disrupt
#print axioms Backward.change_score
#print axioms Backward.restore
#print axioms Backward.several

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Tables", "Machine", "Check", "Game", "Sound", "Circle", "Transfer", "Orbit", "Result", "Domain", "Several"]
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
