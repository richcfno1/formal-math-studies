import Play
import Belt
import Pairing
import March
import Opening
import Rows
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Result
#print ThirdTurn.P
#print ThirdTurn.wins
#print ThirdTurn.start
#print ThirdTurn.Eab
#print ThirdTurn.Gamma
#print ThirdTurn.Belt
#print ThirdTurn.Circuit
#print ThirdTurn.cross
#print ThirdTurn.next
#print ThirdTurn.coord
#print ThirdTurn.twist
#print ThirdTurn.chosen
#check ThirdTurn.options
#check ThirdTurn.three
#check ThirdTurn.march
#check ThirdTurn.protect
#check ThirdTurn.opening_iff
#check ThirdTurn.circuit
#check ThirdTurn.pairing
#check ThirdTurn.normalized
#check ThirdTurn.openings
#check ThirdTurn.classification
#check ThirdTurn.distinct
#check ThirdTurn.conjecture417
#print axioms ThirdTurn.options
#print axioms ThirdTurn.terminal
#print axioms ThirdTurn.jump
#print axioms ThirdTurn.branch
#print axioms ThirdTurn.swap
#print axioms ThirdTurn.pair_invariant
#print axioms ThirdTurn.pairing
#print axioms ThirdTurn.antipode
#print axioms ThirdTurn.parity
#print axioms ThirdTurn.paired
#print axioms ThirdTurn.plus_one
#print axioms ThirdTurn.plus_two
#print axioms ThirdTurn.one_two
#print axioms ThirdTurn.dist_one
#print axioms ThirdTurn.dist_two
#print axioms ThirdTurn.dist_pair
#print axioms ThirdTurn.Belt.ne
#print axioms ThirdTurn.Belt.off
#print axioms ThirdTurn.Belt.fromEdge
#print axioms ThirdTurn.Belt.away
#print axioms ThirdTurn.offer
#print axioms ThirdTurn.cross_sub
#print axioms ThirdTurn.enter
#print axioms ThirdTurn.three_finish
#print axioms ThirdTurn.three
#print axioms ThirdTurn.next_taken
#print axioms ThirdTurn.next_sub
#print axioms ThirdTurn.next_far
#print axioms ThirdTurn.Vacant.after
#print axioms ThirdTurn.march
#print axioms ThirdTurn.landing
#print axioms ThirdTurn.protect
#print axioms ThirdTurn.forward
#print axioms ThirdTurn.backward
#print axioms ThirdTurn.winning_opening
#print axioms ThirdTurn.losing_opening
#print axioms ThirdTurn.tie_behind
#print axioms ThirdTurn.tie_ahead
#print axioms ThirdTurn.tied_opening
#print axioms ThirdTurn.opening_iff
#print axioms ThirdTurn.offset_nat
#print axioms ThirdTurn.offset_inj
#print axioms ThirdTurn.offset_add
#print axioms ThirdTurn.offset_sub
#print axioms ThirdTurn.offset_one
#print axioms ThirdTurn.offset_zero
#print axioms ThirdTurn.origin
#print axioms ThirdTurn.first_vertex
#print axioms ThirdTurn.belt_inj
#print axioms ThirdTurn.twist_alt
#print axioms ThirdTurn.twist_swap
#print axioms ThirdTurn.seam
#print axioms ThirdTurn.forward_add
#print axioms ThirdTurn.triple_zero
#print axioms ThirdTurn.backward_add
#print axioms ThirdTurn.reverse_coord
#print axioms ThirdTurn.belt
#print axioms ThirdTurn.circuit
#print axioms ThirdTurn.normalized
#print axioms ThirdTurn.openings
#print axioms ThirdTurn.losing_reduced
#print axioms ThirdTurn.classification
#print axioms ThirdTurn.distinct
#print axioms ThirdTurn.conjecture417

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Play", "Belt", "Pairing", "March", "Opening", "Rows", "Result"]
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
