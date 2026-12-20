import Game
import Complement
import Core
import Witness
import Criterion
import Extremal
import Pendant
import Gap
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Lights.press
#print Lights.Play
#print Lights.Winnable
#print Lights.change
#print Lights.edges
#print Lights.sizes
#print Lights.maximum
#print Lights.First
#print Lights.predicted
#print Lights.Pendant
#print Lights.Extremal
#print Lights.CountClaim
#print Lights.ShapeClaim
#print Lights.Conjecture1
#check Lights.counterexample
#check Lights.count_false
#check Lights.shape_false
#check Lights.first16
#check Lights.example16
#check Lights.winnable_iff
#check Lights.Family.criterion
#check Lights.estimate
#check Lights.nonpendant
#check Lights.supported_limit
#check Lights.unbounded
#print axioms Lights.change_sub
#print axioms Lights.change_add
#print axioms Lights.change_zero
#print axioms Lights.one_press
#print axioms Lights.reachable
#print axioms Lights.repeat_press
#print axioms Lights.execute
#print axioms Lights.winnable_iff
#print axioms Lights.win_of_kernel
#print axioms Lights.sum_degree
#print axioms Lights.complement
#print axioms Lights.complement_edges
#print axioms Lights.bounded
#print axioms Lights.row
#print axioms Lights.constant
#print axioms Lights.transfers
#print axioms Lights.Core.valid
#print axioms Lights.Core.volume
#print axioms Lights.Core.identify
#print axioms Lights.Core.sum_weight
#print axioms Lights.Core.zero
#print axioms Lights.Family.relation
#print axioms Lights.Family.diagonal
#print axioms Lights.Family.order
#print axioms Lights.Family.neighbors
#print axioms Lights.Family.missing_edges
#print axioms Lights.Family.size
#print axioms Lights.Family.core
#print axioms Lights.Family.leaf
#print axioms Lights.Family.values
#print axioms Lights.Family.sum_constant
#print axioms Lights.Family.zero
#print axioms Lights.Family.criterion
#print axioms Lights.upper
#print axioms Lights.lower
#print axioms Lights.attained
#print axioms Lights.isolated
#print axioms Lights.sparse
#print axioms Lights.ceiling
#print axioms Lights.supports
#print axioms Lights.supported_size
#print axioms Lights.column
#print axioms Lights.total
#print axioms Lights.weight_step
#print axioms Lights.balance
#print axioms Lights.forced
#print axioms Lights.supported_limit
#print axioms Lights.at_end
#print axioms Lights.even_factorial
#print axioms Lights.large_factorial
#print axioms Lights.win
#print axioms Lights.estimate
#print axioms Lights.no_supported
#print axioms Lights.nonpendant
#print axioms Lights.unbounded
#print axioms Lights.first16
#print axioms Lights.example16
#print axioms Lights.count_false
#print axioms Lights.shape_false
#print axioms Lights.counterexample

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Game", "Complement", "Core", "Witness", "Criterion", "Extremal", "Pendant", "Gap", "Answer"]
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
