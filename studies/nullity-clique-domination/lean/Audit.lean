import Definition
import Orthogonal
import Witnesses
import Bound
import Graph
import Domination
import Equations
import Kernel
import Bipartite
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Nullity.matrix
#print Nullity.eta
#print Nullity.Dominates
#print Nullity.gamma
#print Nullity.Conjectured
#print Nullity.Pattern
#print Nullity.Family.graph
#print Nullity.Family.decode
#print Nullity.Works
#check Nullity.counterexample
#check Nullity.family
#check Nullity.unbounded
#check Nullity.allConnected
#check Nullity.corrected
#check Nullity.Family.equality
#check Nullity.sharp
#print axioms Nullity.possible
#print axioms Nullity.best
#print axioms Nullity.domBound
#print axioms Nullity.entry
#print axioms Nullity.sym
#print axioms Nullity.rankNull
#print axioms Nullity.column
#print axioms Nullity.columns
#print axioms Nullity.vanish
#print axioms Nullity.Pattern.atClique
#print axioms Nullity.Pattern.atStable
#print axioms Nullity.Pattern.square
#print axioms Nullity.Pattern.first
#print axioms Nullity.Pattern.second
#print axioms Nullity.rankBound
#print axioms Nullity.privateNeighbor
#print axioms Nullity.stableSet
#print axioms Nullity.nonisolated
#print axioms Nullity.inClique
#print axioms Nullity.corrected
#print axioms Nullity.allConnected
#print axioms Nullity.Family.order
#print axioms Nullity.Family.reach
#print axioms Nullity.Family.connected
#print axioms Nullity.Family.size
#print axioms Nullity.Family.central
#print axioms Nullity.Family.clique
#print axioms Nullity.Family.easyDom
#print axioms Nullity.Family.localDom
#print axioms Nullity.Family.miss
#print axioms Nullity.Family.two
#print axioms Nullity.Family.domination
#print axioms Nullity.Family.innerRow
#print axioms Nullity.Family.outerRow
#print axioms Nullity.Family.innerZero
#print axioms Nullity.Family.outerZero
#print axioms Nullity.Family.opposite
#print axioms Nullity.Family.totalZero
#print axioms Nullity.Family.decoded
#print axioms Nullity.Family.read_onto
#print axioms Nullity.Family.read_back
#print axioms Nullity.Family.read_one
#print axioms Nullity.Family.nullity
#print axioms Nullity.Family.shortKer
#print axioms Nullity.Family.shortInject
#print axioms Nullity.Family.shortNull
#print axioms Nullity.Family.equality
#print axioms Nullity.family
#print axioms Nullity.unbounded
#print axioms Nullity.counterexample
#print axioms Nullity.slope
#print axioms Nullity.intercept
#print axioms Nullity.sharp

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Definition", "Orthogonal", "Witnesses", "Bound", "Graph", "Domination", "Equations", "Kernel", "Bipartite", "Answer"]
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
