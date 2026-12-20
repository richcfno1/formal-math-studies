import Model
import Existence
import Window
import Merge
import Clique
import Gain
import Compare
import Diameter
import Spread
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Randic.vertices
#print Randic.deg
#print Randic.product
#print Randic.phi
#print Randic.score
#print Randic.Has
#print Randic.Legal
#print Randic.Path
#print Randic.Connected
#print Randic.Maximum
#print Randic.Wins
#print Randic.Balanced
#print Randic.Prediction
#print Randic.Conjecture
#print Randic.Far
#print Randic.Short
#print Randic.SmallDiameter
#print Randic.Window
#print Randic.D
#print Randic.count
#check Randic.printed
#check Randic.restricted
#check Randic.refute
#check Randic.family
#check Randic.existence
#check Randic.gap
#check Randic.strongSpread
#check Randic.forces
#check Randic.irregular
#check Randic.diameter
#check Randic.realized
#check Randic.allVertices
#check Randic.global
#print axioms Randic.member
#print axioms Randic.inside
#print axioms Randic.positive
#print axioms Randic.bounded
#print axioms Randic.support
#print axioms Randic.upper
#print axioms Randic.good
#print axioms Randic.monoPhi
#print axioms Randic.weakPhi
#print axioms Randic.finiteSum
#print axioms Randic.realized
#print axioms Randic.Far.swap
#print axioms Randic.Far.avoid
#print axioms Randic.collision
#print axioms Randic.onEdge
#print axioms Randic.impossible
#print axioms Randic.onFamily
#print axioms Randic.merged
#print axioms Randic.step
#print axioms Randic.gain
#print axioms Randic.strictGain
#print axioms Randic.improvement
#print axioms Randic.one
#print axioms Randic.two
#print axioms Randic.diameter
#print axioms Randic.paths
#print axioms Randic.allVertices
#print axioms Randic.wins
#print axioms Randic.global
#print axioms Randic.Window.half
#print axioms Randic.Window.order
#print axioms Randic.Window.small
#print axioms Randic.rising
#print axioms Randic.Window.quad
#print axioms Randic.Window.bigD
#print axioms Randic.Window.identity
#print axioms Randic.Window.comparison
#print axioms Randic.Window.many
#print axioms Randic.Window.between
#print axioms Randic.size
#print axioms Randic.competitor
#print axioms Randic.oldDegree
#print axioms Randic.oldProduct
#print axioms Randic.lower
#print axioms Randic.splitPower
#print axioms Randic.scaleBig
#print axioms Randic.edgeBound
#print axioms Randic.lowBound
#print axioms Randic.separate
#print axioms Randic.forces
#print axioms Randic.incidence
#print axioms Randic.enough
#print axioms Randic.budget
#print axioms Randic.strongSpread
#print axioms Randic.arithmetic
#print axioms Randic.spread
#print axioms Randic.irregular
#print axioms Randic.existence
#print axioms Randic.gap
#print axioms Randic.family
#print axioms Randic.refute
#print axioms Randic.printed
#print axioms Randic.restricted

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Model", "Existence", "Window", "Merge", "Clique", "Gain", "Compare", "Diameter", "Spread", "Answer"]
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
