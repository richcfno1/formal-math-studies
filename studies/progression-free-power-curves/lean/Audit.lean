import Basis
import Sphere
import Ternary
import Tag
import Net
import Analysis
import Rise
import Smooth
import Error
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Curved

#print Curved.band
#print Curved.mask
#print Curved.energy
#print Curved.color
#print Curved.encode
#print Curved.shade
#print Curved.code
#print Curved.cell
#print Curved.tag
#print Curved.point
#print Curved.Net
#print Curved.width
#print Curved.level
#print Curved.near
#print Curved.start
#print Curved.f
#print Curved.snap
#print Curved.seq
#print Curved.curve
#print Curved.path
#print Curved.Twice
#print Curved.Slow
#print Curved.speed
#print Curved.error
#print Curved.Hit
#print Curved.Contains
#print Curved.Long
#print Curved.Inputs
#print Curved.question11
#check Curved.sameMask
#check Curved.exclude
#check Curved.ternary
#check Curved.noCell
#check Curved.commonTag
#check Curved.thin
#check Curved.covered
#check Curved.distance
#check Curved.subpower
#check Curved.rising
#check Curved.smooth
#check Curved.decay
#check Curved.littlePowers
#check Curved.tiny
#check Curved.against
#check Curved.family
#check Curved.allPowers
#check Curved.counterexample
#check Curved.refutation
#print axioms Curved.bits
#print axioms Curved.size
#print axioms Curved.same
#print axioms Curved.peel
#print axioms Curved.separate
#print axioms Curved.splitAP
#print axioms Curved.convex
#print axioms Curved.sameMask
#print axioms Curved.exclude
#print axioms Curved.narrow
#print axioms Curved.ternary
#print axioms Curved.shade_lt
#print axioms Curved.noCell
#print axioms Curved.commonTag
#print axioms Curved.thin
#print axioms Curved.locate
#print axioms Curved.belowSquare
#print axioms Curved.aboveSquare
#print axioms Curved.wide
#print axioms Curved.covered
#print axioms Curved.distance
#print axioms Curved.small
#print axioms Curved.subpower
#print axioms Curved.above
#print axioms Curved.realError
#print axioms Curved.chooseExponent
#print axioms Curved.bound
#print axioms Curved.increment
#print axioms Curved.rising
#print axioms Curved.positive
#print axioms Curved.inNet
#print axioms Curved.fits
#print axioms Curved.once
#print axioms Curved.twice
#print axioms Curved.smooth
#print axioms Curved.decay
#print axioms Curved.littlePowers
#print axioms Curved.speedPos
#print axioms Curved.tiny
#print axioms Curved.against
#print axioms Curved.family
#print axioms Curved.allPowers
#print axioms Curved.counterexample
#print axioms Curved.refutation

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Sphere", "Ternary", "Tag", "Net", "Analysis", "Rise", "Smooth", "Error", "Journal"]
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
