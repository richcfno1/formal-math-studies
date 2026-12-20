import Parameters
import Covers
import Inequality
import Corona
import Formula
import Paths
import Literal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Sharp

#print Roman.NoIso
#print Roman.Dom
#print Roman.Tot
#print Roman.QTR
#print Roman.weight
#print Roman.meet
#print Roman.Pack
#print Roman.Printed
#print Roman.gamma
#print Roman.total
#print Roman.quasi
#print Roman.rho
#print Roman.printedRho
#print Roman.Claim
#print Roman.corona
#print Roman.path
#check Roman.standard
#check Roman.covers
#check Roman.localBound
#check Roman.equality
#check Roman.pendantPack
#check Roman.coronaFormula
#check Roman.pathTotal
#check Roman.printExact
#check Roman.brushValues
#check Roman.literalFailure
#check Roman.unbounded
#check Roman.tight
#print axioms Roman.min_le
#print axioms Roman.optimum
#print axioms Roman.inPeak
#print axioms Roman.peakLe
#print axioms Roman.getDom
#print axioms Roman.getTot
#print axioms Roman.getQTR
#print axioms Roman.flip
#print axioms Roman.extend
#print axioms Roman.openInsert
#print axioms Roman.closedInsert
#print axioms Roman.covers
#print axioms Roman.counting
#print axioms Roman.decomposition
#print axioms Roman.outDom
#print axioms Roman.outTot
#print axioms Roman.localBound
#print axioms Roman.standard
#print axioms Roman.equality
#print axioms Roman.incident
#print axioms Roman.lifted
#print axioms Roman.sole
#print axioms Roman.branches
#print axioms Roman.safe
#print axioms Roman.connected
#print axioms Roman.packingLimit
#print axioms Roman.standardOrder
#print axioms Roman.pendantPack
#print axioms Roman.leafZero
#print axioms Roman.leafTwo
#print axioms Roman.allowance
#print axioms Roman.pointTwo
#print axioms Roman.provision
#print axioms Roman.liftValid
#print axioms Roman.liftWeight
#print axioms Roman.coronaLower
#print axioms Roman.coronaFormula
#print axioms Roman.pathIso
#print axioms Roman.pathConn
#print axioms Roman.atLeast
#print axioms Roman.atMost
#print axioms Roman.pathTotal
#print axioms Roman.leafOnly
#print axioms Roman.projection
#print axioms Roman.distance
#print axioms Roman.printCap
#print axioms Roman.printExact
#print axioms Roman.brushValues
#print axioms Roman.literalFailure
#print axioms Roman.unbounded
#print axioms Roman.fullTotal
#print axioms Roman.tight

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Parameters", "Covers", "Inequality", "Corona", "Formula", "Paths", "Literal", "Sharp"]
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
