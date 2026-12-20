import Model
import Independent
import Parameters
import Binary
import Degree
import Structure
import Omit
import Dense
import Uniform
import Initial
import Triangles
import Five
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print FRel.Cover
#print FRel.Domain
#print FRel.Interior
#print FRel.mult
#print FRel.weight
#print FRel.valid
#print FRel.prob
#print FRel.Class
#print FRel.Best
#print FRel.First
#print FRel.Conjecture
#print FRel.Triple
#print FRel.Free
#print FRel.Small
#print FRel.eps
#print FRel.Center
#print FRel.Test
#print FRel.size
#print FRel.Five.initial
#print FRel.Five.rival
#check FRel.refute
#check FRel.impossible
#check FRel.admissible
#check FRel.noBest
#check FRel.lexLoses
#check FRel.bestFirst
#check FRel.bestSecond
#check FRel.alternatives
#check FRel.Five.counter
#check FRel.sameShape
#check FRel.triangleIso
#print axioms FRel.Interior.valid
#print axioms FRel.counts
#print axioms FRel.weightPos
#print axioms FRel.oneLabel
#print axioms FRel.validCount
#print axioms FRel.complement
#print axioms FRel.freePair
#print axioms FRel.symInj
#print axioms FRel.inPairs
#print axioms FRel.inSingles
#print axioms FRel.smallCount
#print axioms FRel.inSmall
#print axioms FRel.large
#print axioms FRel.countNoTriple
#print axioms FRel.countTriple
#print axioms FRel.smallEps
#print axioms FRel.Small.first
#print axioms FRel.Small.second
#print axioms FRel.Small.loss
#print axioms FRel.Small.upper
#print axioms FRel.validSplit
#print axioms FRel.unionBound
#print axioms FRel.labels
#print axioms FRel.formInj
#print axioms FRel.formCover
#print axioms FRel.binaryEq
#print axioms FRel.binaryCount
#print axioms FRel.binaryContribution
#print axioms FRel.binaryLower
#print axioms FRel.binaryUpper
#print axioms FRel.fewer
#print axioms FRel.plain
#print axioms FRel.zeroCover
#print axioms FRel.notPositive
#print axioms FRel.heavyCount
#print axioms FRel.firstSplit
#print axioms FRel.upperTerm
#print axioms FRel.lowerTerm
#print axioms FRel.lowerExtra
#print axioms FRel.loses
#print axioms FRel.clash
#print axioms FRel.centerIff
#print axioms FRel.below
#print axioms FRel.winsAtFirst
#print axioms FRel.winsAtSecond
#print axioms FRel.disjointTests
#print axioms FRel.missing
#print axioms FRel.connected
#print axioms FRel.addProper
#print axioms FRel.addSpare
#print axioms FRel.spokeCount
#print axioms FRel.spokeProper
#print axioms FRel.spokeSpare
#print axioms FRel.spokeCenter
#print axioms FRel.offSpokes
#print axioms FRel.triangle
#print axioms FRel.missingEdges
#print axioms FRel.inClass
#print axioms FRel.centers
#print axioms FRel.twoPoints
#print axioms FRel.noBest
#print axioms FRel.admissible
#print axioms FRel.refute
#print axioms FRel.send
#print axioms FRel.centredAdj
#print axioms FRel.sameShape
#print axioms FRel.sameProb
#print axioms FRel.bestFirst
#print axioms FRel.lastThree
#print axioms FRel.lexLoses
#print axioms FRel.Five.holesClass
#print axioms FRel.Five.countsInitial
#print axioms FRel.Five.countsRival
#print axioms FRel.Five.initialEdge
#print axioms FRel.Five.ordered
#print axioms FRel.Five.three
#print axioms FRel.Five.middle
#print axioms FRel.Five.reversed
#print axioms FRel.Five.counter
#print axioms FRel.setTriple
#print axioms FRel.triangleIso
#print axioms FRel.exactlyThree
#print axioms FRel.bestSecond
#print axioms FRel.impossible
#print axioms FRel.alternatives

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Model", "Independent", "Parameters", "Binary", "Degree", "Structure", "Omit", "Dense", "Uniform", "Initial", "Triangles", "Five", "Answer"]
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
