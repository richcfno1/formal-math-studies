import Play
import Front
import Pairing
import Recursion
import Geometry
import Opening
import Losing
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Solution
#print HalfTurn.P
#print HalfTurn.wins
#print HalfTurn.start
#print HalfTurn.Eab
#print HalfTurn.Gamma
#print HalfTurn.Ladder
#print HalfTurn.Front
#print HalfTurn.coord
#print HalfTurn.twist
#print HalfTurn.Target
#print HalfTurn.chosen
#check HalfTurn.options
#check HalfTurn.alternating
#check HalfTurn.front_value
#check HalfTurn.opening
#check HalfTurn.bad_opening
#check HalfTurn.pairing
#check HalfTurn.ladder
#check HalfTurn.normalized
#check HalfTurn.openings
#check HalfTurn.generalized
#check HalfTurn.conjecture411
#print axioms HalfTurn.options
#print axioms HalfTurn.forced
#print axioms HalfTurn.reverse_forced
#print axioms HalfTurn.terminal
#print axioms HalfTurn.Ladder.ne
#print axioms HalfTurn.forward_move
#print axioms HalfTurn.loop_back
#print axioms HalfTurn.loop_move
#print axioms HalfTurn.target_rec
#print axioms HalfTurn.last_forward
#print axioms HalfTurn.last_twin
#print axioms HalfTurn.front_value
#print axioms HalfTurn.alternating
#print axioms HalfTurn.Ladder.eq_iff
#print axioms HalfTurn.takeF_front
#print axioms HalfTurn.takeB_front
#print axioms HalfTurn.branchF
#print axioms HalfTurn.branchB
#print axioms HalfTurn.opening
#print axioms HalfTurn.opening_three
#print axioms HalfTurn.bad_forward
#print axioms HalfTurn.bad_opening
#print axioms HalfTurn.bad_three
#print axioms HalfTurn.swap
#print axioms HalfTurn.pair_invariant
#print axioms HalfTurn.pairing
#print axioms HalfTurn.antipode
#print axioms HalfTurn.parity
#print axioms HalfTurn.even_case
#print axioms HalfTurn.coordinate_inj
#print axioms HalfTurn.ladder
#print axioms HalfTurn.odd_case
#print axioms HalfTurn.normalized
#print axioms HalfTurn.openings
#print axioms HalfTurn.generalized
#print axioms HalfTurn.conjecture411

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Play", "Front", "Pairing", "Recursion", "Geometry", "Opening", "Losing", "Solution"]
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
