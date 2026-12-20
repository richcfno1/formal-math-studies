import Triples
import Connected
import Wedge
import Root
import Weights
import Divide
import Origin
import Budget
import Stability
import Model
import Value
import Spine
import Recognition
import Compare
import Trees
import Spanning
import AllGraphs
import Cycles
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Spider.triples
#print Spider.mass
#print Spider.TSO
#print Spider.F
#print Spider.Conjecture
#print Spider.NoTriangle
#print Spider.pairs
#print Spider.centers
#print Spider.Rooted
#print Spider.Rooted.kids
#print Spider.Rooted.active
#print Spider.Rooted.excess
#print Spider.Rooted.extra
#print Spider.w
#print Spider.crown
#print Spider.gain
#print Spider.loss
#print Spider.base
#print Spider.rate
#check Spider.answer
#check Spider.fixedTree
#check Spider.nonpath
#check Spider.rootedBound
#check Spider.Rooted.stability
#check Spider.Rooted.rigid
#check Spider.Rooted.recognize
#check Spider.admissible
#check Spider.value
#check Spider.isoValue
#check Spider.connectedRoot
#check Spider.connectedFixed
#check Spider.connectedSecond
#check Spider.cycleValue
#check Spider.pathValue
#check Spider.ranking
#check Spider.wedges
#check Spider.strict
#check Spider.gap
#print axioms Spider.onThree
#print axioms Spider.onCenter
#print axioms Spider.firstStep
#print axioms Spider.fromHub
#print axioms Spider.within
#print axioms Spider.hub
#print axioms Spider.off
#print axioms Spider.join
#print axioms Spider.obtainPair
#print axioms Spider.unique
#print axioms Spider.wedges
#print axioms Spider.triangle
#print axioms Spider.step
#print axioms Spider.closer
#print axioms Spider.rootAt
#print axioms Spider.Rooted.kid
#print axioms Spider.Rooted.child
#print axioms Spider.Rooted.up
#print axioms Spider.Rooted.rootNbr
#print axioms Spider.Rooted.notChild
#print axioms Spider.Rooted.nbr
#print axioms Spider.Rooted.rootCount
#print axioms Spider.Rooted.count
#print axioms Spider.Rooted.collect
#print axioms Spider.degreePos
#print axioms Spider.Rooted.sizeTail
#print axioms Spider.Rooted.split
#print axioms Spider.Rooted.anti
#print axioms Spider.Rooted.first
#print axioms Spider.Rooted.nextUp
#print axioms Spider.Rooted.tailCount
#print axioms Spider.monoW
#print axioms Spider.baseBounds
#print axioms Spider.lossBounds
#print axioms Spider.gainBounds
#print axioms Spider.leafPremium
#print axioms Spider.branchPay
#print axioms Spider.choosePay
#print axioms Spider.tailBase
#print axioms Spider.price
#print axioms Spider.separate
#print axioms Spider.pairLower
#print axioms Spider.pairExact
#print axioms Spider.Rooted.onActive
#print axioms Spider.Rooted.climb
#print axioms Spider.Rooted.activePos
#print axioms Spider.Rooted.rootSplit
#print axioms Spider.Rooted.rootLow
#print axioms Spider.Rooted.rootSharp
#print axioms Spider.Rooted.bonusPos
#print axioms Spider.Rooted.surplus
#print axioms Spider.Rooted.edgeLow
#print axioms Spider.Rooted.branchLow
#print axioms Spider.Rooted.outsideRoot
#print axioms Spider.Rooted.localLow
#print axioms Spider.Rooted.localSharp
#print axioms Spider.Rooted.clean_iff
#print axioms Spider.Rooted.activeSize
#print axioms Spider.Rooted.bill
#print axioms Spider.Rooted.cancel
#print axioms Spider.Rooted.creditTotal
#print axioms Spider.Rooted.splitTSO
#print axioms Spider.Rooted.stability
#print axioms Spider.Rooted.lower
#print axioms Spider.Rooted.rigid
#print axioms Spider.Rooted.sharp
#print axioms Spider.F_one
#print axioms Spider.degreeTree
#print axioms Spider.Model.centerNbr
#print axioms Spider.Model.reach
#print axioms Spider.Model.centerD
#print axioms Spider.Model.otherD
#print axioms Spider.Model.modelTree
#print axioms Spider.isoValue
#print axioms Spider.value
#print axioms Spider.maximum
#print axioms Spider.Rooted.onTip
#print axioms Spider.Rooted.onSpine
#print axioms Spider.Rooted.tipEnd
#print axioms Spider.Rooted.ancestor
#print axioms Spider.Rooted.linear
#print axioms Spider.Rooted.level
#print axioms Spider.Rooted.spineStep
#print axioms Spider.Rooted.along
#print axioms Spider.Rooted.below
#print axioms Spider.Rooted.tipCount
#print axioms Spider.Rooted.depth
#print axioms Spider.Rooted.high
#print axioms Spider.Rooted.label
#print axioms Spider.Rooted.low
#print axioms Spider.Rooted.bijection
#print axioms Spider.Rooted.maps
#print axioms Spider.Rooted.recognize
#print axioms Spider.smallTree
#print axioms Spider.valueThree
#print axioms Spider.trivialW
#print axioms Spider.crownLarge
#print axioms Spider.compare
#print axioms Spider.starBound
#print axioms Spider.uniform
#print axioms Spider.rootedBound
#print axioms Spider.fixedTree
#print axioms Spider.nonpath
#print axioms Spider.pathDegrees
#print axioms Spider.admissible
#print axioms Spider.forest
#print axioms Spider.extend
#print axioms Spider.tripleMono
#print axioms Spider.incident
#print axioms Spider.gainDegree
#print axioms Spider.strict
#print axioms Spider.connectedRoot
#print axioms Spider.connectedFixed
#print axioms Spider.pathValue
#print axioms Spider.gap
#print axioms Spider.cover
#print axioms Spider.cycleDegrees
#print axioms Spider.cycleTriangle
#print axioms Spider.cycleValue
#print axioms Spider.connectedSecond
#print axioms Spider.answer
#print axioms Spider.ranking

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Triples", "Connected", "Wedge", "Root", "Weights", "Divide", "Origin", "Budget", "Stability", "Model", "Value", "Spine", "Recognition", "Compare", "Trees", "Spanning", "AllGraphs", "Cycles", "Answer"]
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
