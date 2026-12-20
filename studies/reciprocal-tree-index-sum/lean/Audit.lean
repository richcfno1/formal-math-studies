import Definition
import Point
import Root
import Path
import Slack
import Reciprocal
import Cap
import Bounds
import Double
import Gap
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Gao.Sym
#print Gao.Admissible
#print Gao.ti
#print Gao.recip
#print Gao.total
#print Gao.Star.tree
#print Gao.star
#print Gao.Premise
#print Gao.Conclusion
#print Gao.Conjecture
#print Gao.F
#print Gao.frac
#print Gao.Rooted
#print Gao.penalty
#print Gao.Double.tree
#print Gao.Double.gap
#print Gao.Works
#check Gao.crossing
#check Gao.good
#check Gao.increasing
#check Gao.premises
#check Gao.refute
#check Gao.refuteGlobal
#check Gao.family
#check Gao.universal
#check Gao.sharp
#check Gao.Double.near
#print axioms Gao.degreeTree
#print axioms Gao.Star.edge
#print axioms Gao.Star.center
#print axioms Gao.Star.leaf
#print axioms Gao.Star.centerD
#print axioms Gao.Star.leafD
#print axioms Gao.Star.connected
#print axioms Gao.Star.isTree
#print axioms Gao.sym
#print axioms Gao.Sym.reciprocal
#print axioms Gao.starValue
#print axioms Gao.starCount
#print axioms Gao.triangle
#print axioms Gao.step
#print axioms Gao.closer
#print axioms Gao.rootExists
#print axioms Gao.Rooted.kid
#print axioms Gao.Rooted.child
#print axioms Gao.Rooted.up
#print axioms Gao.Rooted.rootNbr
#print axioms Gao.Rooted.notChild
#print axioms Gao.Rooted.nbr
#print axioms Gao.Rooted.rootCount
#print axioms Gao.Rooted.count
#print axioms Gao.Rooted.parLarge
#print axioms Gao.Rooted.collect
#print axioms Gao.degreePos
#print axioms Gao.Rooted.order
#print axioms Gao.Rooted.sizeTail
#print axioms Gao.Rooted.pos
#print axioms Gao.Rooted.split
#print axioms Gao.Rooted.total
#print axioms Gao.Rooted.countBy
#print axioms Gao.Rooted.degrees
#print axioms Gao.fracRange
#print axioms Gao.fracMono
#print axioms Gao.fracInc
#print axioms Gao.increasing
#print axioms Gao.leaf
#print axioms Gao.lower
#print axioms Gao.good
#print axioms Gao.largeSlope
#print axioms Gao.largeValue
#print axioms Gao.twoBig
#print axioms Gao.smallValue
#print axioms Gao.point
#print axioms Gao.pathPoint
#print axioms Gao.pathDegrees
#print axioms Gao.Rooted.incidence
#print axioms Gao.Rooted.pathBounds
#print axioms Gao.Rooted.pathEquality
#print axioms Gao.pathValues
#print axioms Gao.tax
#print axioms Gao.Rooted.nz
#print axioms Gao.Rooted.maxW
#print axioms Gao.Rooted.sumW
#print axioms Gao.Rooted.add
#print axioms Gao.Rooted.incident
#print axioms Gao.Rooted.starTI
#print axioms Gao.Rooted.expand
#print axioms Gao.Rooted.deficit
#print axioms Gao.Rooted.deficitLB
#print axioms Gao.Rooted.starBest
#print axioms Gao.tangent
#print axioms Gao.hubMono
#print axioms Gao.Rooted.sizeReal
#print axioms Gao.Rooted.posReal
#print axioms Gao.Rooted.starVal
#print axioms Gao.Rooted.starLeast
#print axioms Gao.Rooted.starHub
#print axioms Gao.Rooted.extra
#print axioms Gao.single
#print axioms Gao.linear
#print axioms Gao.crossTerms
#print axioms Gao.netBound
#print axioms Gao.cap
#print axioms Gao.Rooted.capSum
#print axioms Gao.tiny
#print axioms Gao.small
#print axioms Gao.premises
#print axioms Gao.universal
#print axioms Gao.Double.connected
#print axioms Gao.Double.inj
#print axioms Gao.Double.center
#print axioms Gao.Double.side
#print axioms Gao.Double.out
#print axioms Gao.Double.hubD
#print axioms Gao.Double.tipD
#print axioms Gao.Double.card
#print axioms Gao.Double.isTree
#print axioms Gao.Double.degL
#print axioms Gao.Double.value
#print axioms Gao.Double.base
#print axioms Gao.Double.loss
#print axioms Gao.Double.formula
#print axioms Gao.Double.simple
#print axioms Gao.Double.reserve
#print axioms Gao.Double.violate
#print axioms Gao.Double.near
#print axioms Gao.crossing
#print axioms Gao.family
#print axioms Gao.fails
#print axioms Gao.refute
#print axioms Gao.refuteGlobal
#print axioms Gao.sharp

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Definition", "Point", "Root", "Path", "Slack", "Reciprocal", "Cap", "Bounds", "Double", "Gap", "Answer"]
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
