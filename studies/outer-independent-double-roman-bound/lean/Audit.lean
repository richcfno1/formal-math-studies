import Definition
import Cover
import Groups
import Labels
import Weight
import Spanning
import Exact
import Example
import Triangles
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Roman.OIDR
#print Roman.gamma
#print Roman.cycles
#print Roman.Cactus
#print Roman.Bound
#print Roman.Conjecture
#print Roman.excess
#print Roman.Plan.label
#print Roman.Family.graph
#check Roman.cactusResult
#check Roman.literal
#check Roman.allConnected
#check Roman.allCycles
#check Roman.byColor
#check Roman.classification
#check Roman.excess_le
#check Roman.Family.sharp
#print axioms Roman.possible
#print axioms Roman.attained
#print axioms Roman.upper
#print axioms Roman.cycleMem
#print axioms Roman.tiny
#print axioms Roman.tinyCactus
#print axioms Roman.posDegree
#print axioms Roman.reaches
#print axioms Roman.leafAdj
#print axioms Roman.addPoint
#print axioms Roman.insertCost
#print axioms Roman.matchingStep
#print axioms Roman.cover
#print axioms Roman.partsExist
#print axioms Roman.Parts.small
#print axioms Roman.Parts.member
#print axioms Roman.Parts.heavy
#print axioms Roman.Parts.empty
#print axioms Roman.Parts.fixed
#print axioms Roman.Parts.more
#print axioms Roman.Parts.rests
#print axioms Roman.Parts.partition
#print axioms Roman.Parts.total
#print axioms Roman.Plan.range
#print axioms Roman.Plan.high
#print axioms Roman.Plan.support
#print axioms Roman.Plan.separated
#print axioms Roman.Plan.valid
#print axioms Roman.Plan.groupSum
#print axioms Roman.Plan.weight
#print axioms Roman.Plan.localBound
#print axioms Roman.Plan.sumBound
#print axioms Roman.count
#print axioms Roman.byColor
#print axioms Roman.allConnected
#print axioms Roman.route
#print axioms Roman.oneCycle
#print axioms Roman.excess_le
#print axioms Roman.allCycles
#print axioms Roman.positiveAt
#print axioms Roman.firstBound
#print axioms Roman.secondBound
#print axioms Roman.classification
#print axioms Roman.cactusResult
#print axioms Roman.literal
#print axioms Roman.Family.pair
#print axioms Roman.Family.side
#print axioms Roman.Family.hub
#print axioms Roman.Family.leaf
#print axioms Roman.Family.connected
#print axioms Roman.Family.order
#print axioms Roman.Family.pendant
#print axioms Roman.Family.enters
#print axioms Roman.Family.cross
#print axioms Roman.Family.joined
#print axioms Roman.Family.within
#print axioms Roman.Family.along
#print axioms Roman.Family.form
#print axioms Roman.Family.cactus
#print axioms Roman.Family.atMost
#print axioms Roman.Family.cost
#print axioms Roman.Family.block
#print axioms Roman.Family.lower
#print axioms Roman.Family.sharp

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Definition", "Cover", "Groups", "Labels", "Weight", "Spanning", "Exact", "Example", "Triangles", "Answer"]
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
