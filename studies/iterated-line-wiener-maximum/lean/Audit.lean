import Metric
import Edges
import Averaging
import Relabel
import Maximum
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Literal
open Ratio

#print Ratio.Graph
#print Ratio.Full
#print Ratio.complete
#print Ratio.Walk
#print Ratio.Connected
#print Ratio.d
#print Ratio.Edge
#print Ratio.line
#print Ratio.vertices
#print Ratio.W
#print Ratio.iterMass
#print Ratio.R
#print Ratio.unordered
#print Ratio.literal
#print Ratio.Maximum
#check Ratio.exact_result
#check Ratio.maximum_conjecture
#print axioms Ratio.Reach.shortest
#print axioms Ratio.Walk.bound
#print axioms Ratio.Reach.pos
#print axioms Ratio.d_symm
#print axioms Ratio.d_absent
#print axioms Ratio.mass_all
#print axioms Ratio.complete_dist
#print axioms Ratio.Walk.lift
#print axioms Ratio.Connected.line
#print axioms Ratio.line_any
#print axioms Ratio.Walk.lower
#print axioms Ratio.endpoint_min
#print axioms Ratio.Triangle.line
#print axioms Ratio.Bound.next
#print axioms Ratio.Bound.lift
#print axioms Ratio.Bound.total
#print axioms Ratio.Bound.iterate
#print axioms Ratio.Iso.metric
#print axioms Ratio.Iso.line
#print axioms Ratio.Iso.mass_eq
#print axioms Ratio.Iso.iter
#print axioms Ratio.Connected.copy
#print axioms Ratio.two_points
#print axioms Ratio.total_constant
#print axioms Ratio.total_mass
#print axioms Ratio.mass_pos
#print axioms Ratio.mean_strict
#print axioms Ratio.mean_bound
#print axioms Ratio.product_bound
#print axioms Ratio.ratio_bound
#print axioms Ratio.maximum_conjecture
#print axioms Ratio.mass_twice
#print axioms Ratio.W_unordered
#print axioms Ratio.iter_literal
#print axioms Ratio.ratio_literal
#print axioms Ratio.exact_result

#check Ratio.Clique.iso
#print axioms Ratio.Clique.iso

#check Ratio.Edge.contains
#print axioms Ratio.Edge.contains

#check Ratio.Edge.live
#print axioms Ratio.Edge.live

#check Ratio.Edge.within
#print axioms Ratio.Edge.within

#check Ratio.Iso.edge
#print axioms Ratio.Iso.edge

#check Ratio.Iso.symm
#print axioms Ratio.Iso.symm

#check Ratio.Iso.transfer
#print axioms Ratio.Iso.transfer

#check Ratio.Iso.walk
#print axioms Ratio.Iso.walk

#check Ratio.Sub.edge
#print axioms Ratio.Sub.edge

#check Ratio.Sub.line
#print axioms Ratio.Sub.line

#check Ratio.Sub.top
#print axioms Ratio.Sub.top

#check Ratio.Walk.append
#print axioms Ratio.Walk.append

#check Ratio.Walk.one
#print axioms Ratio.Walk.one

#check Ratio.Walk.reach
#print axioms Ratio.Walk.reach

#check Ratio.Walk.reverse
#print axioms Ratio.Walk.reverse

#check Ratio.common
#print axioms Ratio.common

#check Ratio.complete_connected
#print axioms Ratio.complete_connected

#check Ratio.copy_iso
#print axioms Ratio.copy_iso

#check Ratio.d_self
#print axioms Ratio.d_self

#check Ratio.line_upper
#print axioms Ratio.line_upper

#check Ratio.mean_large
#print axioms Ratio.mean_large

#check Ratio.one_for_all
#print axioms Ratio.one_for_all

#check Ratio.total_value
#print axioms Ratio.total_value

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Metric", "Edges", "Averaging", "Relabel", "Maximum", "Literal"]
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
