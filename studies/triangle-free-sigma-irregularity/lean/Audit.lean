import Pairs
import Rounding
import Sides
import Stability
import Models
import Extrema
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Literal

#print Irregularity.unordered
#print Irregularity.sigma
#print Irregularity.Graph
#print Irregularity.Connected
#print Irregularity.Free
#print Irregularity.d
#print Irregularity.N
#print Irregularity.twiceSigma
#print Irregularity.deficit
#print Irregularity.Parts
#print Irregularity.Sides
#print Irregularity.holes
#print Irregularity.CompleteBipartite
#print Irregularity.Model
#print Irregularity.Family
#print Irregularity.Scope
#print Irregularity.Admissible
#print Irregularity.loss
#print Irregularity.Best
#print Irregularity.Maximizes
#check Irregularity.Sides.stability
#check Irregularity.exact_result
#check Irregularity.conjecture
#check Irregularity.runner_up
#print axioms Irregularity.pairs
#print axioms Irregularity.gap
#print axioms Irregularity.oriented
#print axioms Irregularity.Free.degrees
#print axioms Irregularity.slack
#print axioms Irregularity.nonfull_bound
#print axioms Irregularity.tiny
#print axioms Irregularity.Sides.free
#print axioms Irregularity.Full.sides
#print axioms Irregularity.blank
#print axioms Irregularity.Sides.weight
#print axioms Irregularity.Sides.total_mass
#print axioms Irregularity.Sides.payment
#print axioms Irregularity.Sides.incidence
#print axioms Irregularity.Sides.local_limit
#print axioms Irregularity.Sides.stability
#print axioms Irregularity.Sides.coarse
#print axioms Irregularity.Sides.two_or_more
#print axioms Irregularity.Sides.zero
#print axioms Irregularity.Sides.one
#print axioms Irregularity.CompleteBipartite.zero
#print axioms Irregularity.Sides.room
#print axioms Irregularity.Sides.mirror
#print axioms Irregularity.exists_best
#print axioms Irregularity.crossing
#print axioms Irregularity.rounding
#print axioms Irregularity.Best.strict
#print axioms Irregularity.build_sides
#print axioms Irregularity.build_holes
#print axioms Irregularity.anchors
#print axioms Irregularity.parts_of_size
#print axioms Irregularity.realize
#print axioms Irregularity.Model.admissible
#print axioms Irregularity.Model.value
#print axioms Irregularity.exclusion
#print axioms Irregularity.sharp
#print axioms Irregularity.optimal
#print axioms Irregularity.attained
#print axioms Irregularity.exact_result
#print axioms Irregularity.conjecture
#print axioms Irregularity.runner_up
#check Irregularity.literal
#check Irregularity.sharp_value
#print axioms Irregularity.unordered_twice
#print axioms Irregularity.double
#print axioms Irregularity.literal
#print axioms Irregularity.sharp_value
#check Irregularity.Connected.neighbor
#print axioms Irregularity.Connected.neighbor

#check Irregularity.Free.disjoint
#print axioms Irregularity.Free.disjoint

#check Irregularity.Parts.mem
#print axioms Irregularity.Parts.mem

#check Irregularity.Parts.split
#print axioms Irregularity.Parts.split

#check Irregularity.Parts.total
#print axioms Irregularity.Parts.total

#check Irregularity.Sides.absent
#print axioms Irregularity.Sides.absent

#check Irregularity.Sides.flip
#print axioms Irregularity.Sides.flip

#check Irregularity.Sides.masses
#print axioms Irregularity.Sides.masses

#check Irregularity.Sides.restrict
#print axioms Irregularity.Sides.restrict

#check Irregularity.above_constant
#print axioms Irregularity.above_constant

#check Irregularity.mem_N
#print axioms Irregularity.mem_N

#check Irregularity.mem_hole
#print axioms Irregularity.mem_hole

#check Irregularity.pos
#print axioms Irregularity.pos

#check Irregularity.sum_d
#print axioms Irregularity.sum_d

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Pairs", "Rounding", "Sides", "Stability", "Models", "Extrema", "Literal"]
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
