import Graph
import Geodesic
import Zigzag
import Density
import Shape
import Shortcuts
import Counting
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Refutation
open Wiener

#print Wiener.Walk
#print Wiener.dist
#print Wiener.W
#print Wiener.Orientation
#print Wiener.Simple
#print Wiener.TwoConnected
#print Wiener.Chordal
#print Wiener.Conjecture
#print Wiener.cone
#print Wiener.Zig.dir
#check Wiener.strict_upper
#check Wiener.lower
#check Wiener.family
#check Wiener.refute
#print axioms Wiener.Reach.shortest
#print axioms Wiener.Walk.bound
#print axioms Wiener.Strong.rev_W
#print axioms Wiener.Walk.chain
#print axioms Wiener.Chain.desc
#print axioms Wiener.Hub.split
#print axioms Wiener.pair_bound
#print axioms Wiener.row_bound
#print axioms Wiener.make_frame
#print axioms Wiener.Frame.max_sum
#print axioms Wiener.sum_global
#print axioms Wiener.Frame.density
#print axioms Wiener.exists_frame
#print axioms Wiener.Frame.row_segment
#print axioms Wiener.Frame.chord_bound
#print axioms Wiener.Frame.up
#print axioms Wiener.Frame.few_dirty
#print axioms Wiener.many_starts
#print axioms Wiener.Frame.start_gain
#print axioms Wiener.Frame.impossible
#print axioms Wiener.strict_upper
#print axioms Wiener.Zig.good
#print axioms Wiener.Zig.connected
#print axioms Wiener.lower
#print axioms Wiener.simple_cone
#print axioms Wiener.two_cone
#print axioms Wiener.chordal_cone
#print axioms Wiener.four_cone
#print axioms Wiener.triangle_cone
#print axioms Wiener.family
#print axioms Wiener.refute

#check Wiener.F_mono
#print axioms Wiener.F_mono

#check Wiener.F_sum
#print axioms Wiener.F_sum

#check Wiener.Frame.base
#print axioms Wiener.Frame.base

#check Wiener.Frame.desc
#print axioms Wiener.Frame.desc

#check Wiener.Frame.distance
#print axioms Wiener.Frame.distance

#check Wiener.Frame.height_bound
#print axioms Wiener.Frame.height_bound

#check Wiener.Frame.inj
#print axioms Wiener.Frame.inj

#check Wiener.Frame.total
#print axioms Wiener.Frame.total

#check Wiener.LocalBase.hub
#print axioms Wiener.LocalBase.hub

#check Wiener.Orientation.reverse
#print axioms Wiener.Orientation.reverse

#check Wiener.Reach.trans
#print axioms Wiener.Reach.trans

#check Wiener.Shape.exists_at
#print axioms Wiener.Shape.exists_at

#check Wiener.Shape.inj
#print axioms Wiener.Shape.inj

#check Wiener.Shape.later
#print axioms Wiener.Shape.later

#check Wiener.Shape.small
#print axioms Wiener.Shape.small

#check Wiener.Shape.unique
#print axioms Wiener.Shape.unique

#check Wiener.Strong.rev_dist
#print axioms Wiener.Strong.rev_dist

#check Wiener.Strong.reverse
#print axioms Wiener.Strong.reverse

#check Wiener.Strong.tri
#print axioms Wiener.Strong.tri

#check Wiener.Walk.append
#print axioms Wiener.Walk.append

#check Wiener.Walk.one
#print axioms Wiener.Walk.one

#check Wiener.Walk.reach
#print axioms Wiener.Walk.reach

#check Wiener.Walk.reverse
#print axioms Wiener.Walk.reverse

#check Wiener.Zig.cost
#print axioms Wiener.Zig.cost

#check Wiener.clean_neighbors
#print axioms Wiener.clean_neighbors

#check Wiener.credit_nonneg
#print axioms Wiener.credit_nonneg

#check Wiener.dist_self
#print axioms Wiener.dist_self

#check Wiener.gain_nonneg
#print axioms Wiener.gain_nonneg

#check Wiener.goodSet_spec
#print axioms Wiener.goodSet_spec

#check Wiener.rev_rev
#print axioms Wiener.rev_rev

#check Wiener.sum_injected
#print axioms Wiener.sum_injected

#check Wiener.sum_pair
#print axioms Wiener.sum_pair

#check Wiener.twice_levels
#print axioms Wiener.twice_levels

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Graph", "Geodesic", "Zigzag", "Density", "Shape", "Shortcuts", "Counting", "Refutation"]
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
