import Triples
import Connected
import Radical
import Wedge
import Normalize
import Balance
import Price
import Structure
import Centers
import Payment
import Bipartite
import Bound
import Answer
import Canonical
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Further

#print Triple.NoTriangle
#print Triple.CompleteParts
#print Triple.Balanced
#print Triple.triples
#print Triple.mass
#print Triple.TSO
#print Triple.Conjecture
#print Triple.pairs
#print Triple.centers
#print Triple.rad
#print Triple.g
#print Triple.raw
#print Triple.cap
#print Triple.price
#print Triple.Split
#print Triple.Ceiling
#print Triple.Tight
#print Triple.active
#print Triple.K
#print Triple.HasCut
#check Triple.answer
#check Triple.result
#check Triple.maximum
#check Triple.sharp
#check Triple.value
#check Triple.refined
#check Triple.upper
#check Triple.nonBipartite
#check Triple.growth
#check Triple.wedges
#check Triple.canonical
#check Triple.balancedK
#check Triple.equality
#check Triple.rawStrict
#check Triple.factor
#print axioms Triple.onThree
#print axioms Triple.onCenter
#print axioms Triple.firstStep
#print axioms Triple.fromHub
#print axioms Triple.within
#print axioms Triple.hub
#print axioms Triple.off
#print axioms Triple.join
#print axioms Triple.obtainPair
#print axioms Triple.unique
#print axioms Triple.wedges
#print axioms Triple.radSq
#print axioms Triple.radPos
#print axioms Triple.rawPos
#print axioms Triple.gMono
#print axioms Triple.pieces
#print axioms Triple.pricePos
#print axioms Triple.zPos
#print axioms Triple.zMono
#print axioms Triple.lossAnti
#print axioms Triple.normalized
#print axioms Triple.lossEq
#print axioms Triple.factor
#print axioms Triple.amplitude
#print axioms Triple.stronger
#print axioms Triple.rawStrict
#print axioms Triple.Split.total
#print axioms Triple.imbalance
#print axioms Triple.bridge
#print axioms Triple.bridgeG
#print axioms Triple.exactPrice
#print axioms Triple.fullPrice
#print axioms Triple.edgePrice
#print axioms Triple.equality
#print axioms Triple.incident
#print axioms Triple.separate
#print axioms Triple.limits
#print axioms Triple.automatic
#print axioms Triple.tightSat
#print axioms Triple.opposite
#print axioms Triple.foundParts
#print axioms Triple.rigidity
#print axioms Triple.oneMass
#print axioms Triple.choose
#print axioms Triple.count
#print axioms Triple.centersBound
#print axioms Triple.centersExact
#print axioms Triple.transpose
#print axioms Triple.splitSum
#print axioms Triple.localCharge
#print axioms Triple.localExact
#print axioms Triple.settle
#print axioms Triple.leftNeighbors
#print axioms Triple.rightNeighbors
#print axioms Triple.fromLeft
#print axioms Triple.fromRight
#print axioms Triple.bipartiteTight
#print axioms Triple.bipartiteFree
#print axioms Triple.bipartiteConnected
#print axioms Triple.construct
#print axioms Triple.received
#print axioms Triple.firstBound
#print axioms Triple.firstExact
#print axioms Triple.refined
#print axioms Triple.whole
#print axioms Triple.lastBound
#print axioms Triple.upper
#print axioms Triple.allActive
#print axioms Triple.value
#print axioms Triple.sharp
#print axioms Triple.maximum
#print axioms Triple.answer
#print axioms Triple.orderK
#print axioms Triple.balancedK
#print axioms Triple.canonical
#print axioms Triple.transport
#print axioms Triple.result
#print axioms Triple.noInside
#print axioms Triple.fullEdge
#print axioms Triple.noCut
#print axioms Triple.radGrow
#print axioms Triple.growth
#print axioms Triple.nonBipartite

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Triples", "Connected", "Radical", "Wedge", "Normalize", "Balance", "Price", "Structure", "Centers", "Payment", "Bipartite", "Bound", "Answer", "Canonical", "Further"]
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
