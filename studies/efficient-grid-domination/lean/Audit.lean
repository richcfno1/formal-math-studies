import Grid
import Distance
import Plane
import Corners
import Small
import Words
import Orientation
import Edges
import Certificates
import Construct
import Answer
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Reading

#print Grid.Adj
#print Grid.Efficient
#print Grid.Auto
#print Grid.Same
#print Grid.classes
#print Grid.count
#print Grid.extend
#print Grid.Mark
#print Grid.hit
#print Grid.rule
#print Grid.valid
#print Grid.different
#print Grid.certify
#print Grid.Conjecture71
#check Grid.counterexample
#check Grid.exponential
#check Grid.eventual
#check Grid.first
#check Grid.eight
#check Grid.good
#check Grid.distinguish
#check Grid.lower_of_certify
#check Grid.atLeast
#print axioms Grid.orbit_bound
#print axioms Grid.inside
#print axioms Grid.coords
#print axioms Grid.vertex
#print axioms Grid.unit
#print axioms Grid.diagonal
#print axioms Grid.tri_span
#print axioms Grid.tri
#print axioms Grid.towards
#print axioms Grid.advance
#print axioms Grid.contract
#print axioms Grid.isometry
#print axioms Grid.corner_of_far
#print axioms Grid.corner_ext
#print axioms Grid.one_eq
#print axioms Grid.second_ext
#print axioms Grid.determines
#print axioms Grid.eight
#print axioms Grid.markA
#print axioms Grid.markB
#print axioms Grid.off
#print axioms Grid.plane
#print axioms Grid.exists_mark
#print axioms Grid.one_mark
#print axioms Grid.read
#print axioms Grid.lower_flip
#print axioms Grid.upper_flip
#print axioms Grid.periodic
#print axioms Grid.top
#print axioms Grid.bottom
#print axioms Grid.left
#print axioms Grid.right
#print axioms Grid.retained
#print axioms Grid.single
#print axioms Grid.good
#print axioms Grid.recover
#print axioms Grid.distinguish
#print axioms Grid.labelled
#print axioms Grid.exponential
#print axioms Grid.exponent
#print axioms Grid.eventual
#print axioms Grid.first
#print axioms Grid.counterexample
#print axioms Grid.at_cell
#print axioms Grid.single_finite
#print axioms Grid.witness
#print axioms Grid.verified
#print axioms Grid.positions
#print axioms Grid.side
#print axioms Grid.lower_of_certify
#print axioms Grid.lower2
#print axioms Grid.lower4
#print axioms Grid.lower8
#print axioms Grid.lower16
#print axioms Grid.atLeast

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Grid", "Distance", "Plane", "Corners", "Small", "Words", "Orientation", "Edges", "Certificates", "Construct", "Answer", "Reading"]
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
