import Ring
import Coordinates
import Words
import Residue
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Outcome
#print Kotzig.Legal
#print Kotzig.Lost
#print Kotzig.Gamma
#print Kotzig.Shift
#print Kotzig.Step
#print Kotzig.P
#print Kotzig.View
#print Kotzig.WordP
#print Kotzig.ones
#print Kotzig.tail
#print Kotzig.Ending
#print Kotzig.Fence
#print Kotzig.mark
#print Kotzig.pureMark
#print Kotzig.residue
#print Kotzig.Wins
#check Kotzig.Shift.reverse
#check Kotzig.p_iff
#check Kotzig.p_rules
#check Kotzig.View.move
#check Kotzig.View.available
#check Kotzig.View.after
#check Kotzig.equivalent
#check Kotzig.starts
#check Kotzig.reverse_p
#check Kotzig.adjacent_p
#check Kotzig.front_loss
#check Kotzig.one_rule
#check Kotzig.two_rule
#check Kotzig.zero_base
#check Kotzig.locks
#check Kotzig.fence_rule
#check Kotzig.pure_rule
#check Kotzig.forward_rule
#check Kotzig.ring_rule
#check Kotzig.all_rings
#check Kotzig.reflected
#check Kotzig.conjecture420
#check Kotzig.conjecture421
#check Kotzig.periods
#check Kotzig.wins_shift
#check Kotzig.first_clockwise
#check Kotzig.first_back
#print axioms Kotzig.Shift.len
#print axioms Kotzig.Shift.lt
#print axioms Kotzig.Shift.reverse
#print axioms Kotzig.Step.lt
#print axioms Kotzig.p_iff
#print axioms Kotzig.one_iff
#print axioms Kotzig.back_iff
#print axioms Kotzig.p_rules
#print axioms Kotzig.jump_ne
#print axioms Kotzig.View.move
#print axioms Kotzig.View.available
#print axioms Kotzig.View.after
#print axioms Kotzig.view_start
#print axioms Kotzig.equivalent
#print axioms Kotzig.starts
#print axioms Kotzig.reverse_p
#print axioms Kotzig.adjacent_p
#print axioms Kotzig.ones_start
#print axioms Kotzig.ones_end
#print axioms Kotzig.tail_start
#print axioms Kotzig.tail_end
#print axioms Kotzig.Ending.last
#print axioms Kotzig.Ending.prefix
#print axioms Kotzig.Ending.zero_shift
#print axioms Kotzig.front_loss
#print axioms Kotzig.one_rule
#print axioms Kotzig.two_rule
#print axioms Kotzig.last_pair
#print axioms Kotzig.zero_base
#print axioms Kotzig.locks
#print axioms Kotzig.fence_rule
#print axioms Kotzig.pure_rule
#print axioms Kotzig.forward_rule
#print axioms Kotzig.ring_rule
#print axioms Kotzig.all_rings
#print axioms Kotzig.reflected
#print axioms Kotzig.conjecture420
#print axioms Kotzig.conjecture421
#print axioms Kotzig.periods
#print axioms Kotzig.wins_shift
#print axioms Kotzig.first_clockwise
#print axioms Kotzig.first_back

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Ring", "Coordinates", "Words", "Residue", "Outcome"]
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
