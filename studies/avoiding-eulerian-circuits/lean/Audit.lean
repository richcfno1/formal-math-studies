import Graph
import Loop
import Theta
import Minimum
import Route
import Euler
import Schedule
import Family
import Mirror
import Witness
import Forced
import Criterion
import AllStarts
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Classification

#print Avoid.Graph
#print Avoid.Graph.Adj
#print Avoid.Graph.Bipartite
#print Avoid.Graph.Connected
#print Avoid.Uses
#print Avoid.Circuit
#print Avoid.Apart
#print Avoid.Doubly
#print Avoid.Least
#print Avoid.Witness
#print Avoid.conjecture
#print Avoid.Lengths.graph
#print Avoid.Lengths.Range
#print Avoid.Lengths.Feasible
#print Avoid.Lengths.Test
#check Avoid.main
#check Avoid.lower
#check Avoid.Lengths.family
#check Avoid.Lengths.two_tours
#check Avoid.Lengths.interior_iff
#check Avoid.Lengths.all_starts
#check Avoid.Lengths.classification
#print axioms Avoid.ordered
#print axioms Avoid.same_link
#print axioms Avoid.turn
#print axioms Avoid.separate
#print axioms Avoid.build
#print axioms Avoid.Circuit.visits
#print axioms Avoid.Circuit.no_return
#print axioms Avoid.Circuit.exits
#print axioms Avoid.skip_pre
#print axioms Avoid.only_one
#print axioms Avoid.get_loop
#print axioms Avoid.two_choices
#print axioms Avoid.progress
#print axioms Avoid.forced_collision
#print axioms Avoid.Apart.flip
#print axioms Avoid.lower
#print axioms Avoid.Lengths.left
#print axioms Avoid.Lengths.right
#print axioms Avoid.Lengths.position
#print axioms Avoid.Lengths.point_eq
#print axioms Avoid.Lengths.point_ne
#print axioms Avoid.Lengths.simple_edges
#print axioms Avoid.Lengths.all_points
#print axioms Avoid.Lengths.step
#print axioms Avoid.Lengths.line
#print axioms Avoid.Lengths.near
#print axioms Avoid.Lengths.edges
#print axioms Avoid.Lengths.order
#print axioms Avoid.Lengths.reflect
#print axioms Avoid.Lengths.begins
#print axioms Avoid.Lengths.ends
#print axioms Avoid.Lengths.loc_near
#print axioms Avoid.Lengths.each
#print axioms Avoid.Lengths.legA
#print axioms Avoid.Lengths.legB
#print axioms Avoid.Lengths.legC
#print axioms Avoid.Lengths.legD
#print axioms Avoid.Lengths.Frame.rotate
#print axioms Avoid.Lengths.onA
#print axioms Avoid.Lengths.onB
#print axioms Avoid.Lengths.onC
#print axioms Avoid.Lengths.onD
#print axioms Avoid.Lengths.run_circuit
#print axioms Avoid.Lengths.facing
#print axioms Avoid.Lengths.parallel
#print axioms Avoid.Lengths.launch
#print axioms Avoid.Lengths.enough
#print axioms Avoid.Lengths.ready
#print axioms Avoid.Lengths.two_tours
#print axioms Avoid.Doubly.connected
#print axioms Avoid.optimum
#print axioms Avoid.Lengths.same_color
#print axioms Avoid.Lengths.not_two_color
#print axioms Avoid.Lengths.family
#print axioms Avoid.Lengths.model_range
#print axioms Avoid.Lengths.exists_even
#print axioms Avoid.main
#print axioms Avoid.Circuit.reverse
#print axioms Avoid.Apart.reverse
#print axioms Avoid.midpoint
#print axioms Avoid.delay
#print axioms Avoid.Lengths.frame_of
#print axioms Avoid.Lengths.fill
#print axioms Avoid.Lengths.room
#print axioms Avoid.Lengths.room_two
#print axioms Avoid.Lengths.neighbor
#print axioms Avoid.Lengths.first_step
#print axioms Avoid.Lengths.follow_left
#print axioms Avoid.Lengths.follow_right
#print axioms Avoid.Lengths.continue_on
#print axioms Avoid.Lengths.enter
#print axioms Avoid.Lengths.reverse_other
#print axioms Avoid.Lengths.feasible_plan
#print axioms Avoid.Lengths.split_dirs
#print axioms Avoid.Lengths.necessary_ordered
#print axioms Avoid.Lengths.interior_iff
#print axioms Avoid.Lengths.hub_arrival
#print axioms Avoid.Lengths.spread
#print axioms Avoid.Lengths.hub_plan
#print axioms Avoid.Lengths.all_starts
#print axioms Avoid.Lengths.shortest
#print axioms Avoid.Lengths.balances
#print axioms Avoid.Lengths.imbalances
#print axioms Avoid.Lengths.auto_check
#print axioms Avoid.Lengths.exhaustive
#print axioms Avoid.Lengths.classification

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Graph", "Loop", "Theta", "Minimum", "Route", "Euler", "Schedule", "Family", "Mirror", "Witness", "Forced", "Criterion", "AllStarts", "Classification"]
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
