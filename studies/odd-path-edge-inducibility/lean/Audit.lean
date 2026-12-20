import PathGraph
import Cycle
import Smoothing
import ChoiceSet
import Enumeration
import Alternating
import Optimal
import Padding
import Rigidity
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Refutation

#print OddPaths.Graph
#print OddPaths.Graph.adj
#print OddPaths.Graph.size
#print OddPaths.Graph.isPath
#print OddPaths.Graph.paths
#print OddPaths.Graph.copies
#print OddPaths.near
#print OddPaths.attainable
#print OddPaths.rho
#print OddPaths.claimed
#print OddPaths.prediction
#print OddPaths.Conjecture10
#print OddPaths.Point
#print OddPaths.Arc
#print OddPaths.arc
#print OddPaths.cycle
#print OddPaths.Config
#print OddPaths.chosen
#print OddPaths.alt
#print OddPaths.parts
#check OddPaths.counterexample
#check OddPaths.fails
#check OddPaths.nine
#check OddPaths.ratio
#check OddPaths.all_sizes
#check OddPaths.exact_count
#check OddPaths.construction_count
#check OddPaths.construction_size
#check OddPaths.alternating_best
#check OddPaths.alternating_only
#check OddPaths.Graph.represents
#check OddPaths.attained
#check OddPaths.below
#print axioms OddPaths.Graph.symm
#print axioms OddPaths.Graph.loop
#print axioms OddPaths.Graph.represents
#print axioms OddPaths.Graph.mem_paths
#print axioms OddPaths.Graph.live
#print axioms OddPaths.Graph.on_ends
#print axioms OddPaths.Graph.copies_bound
#print axioms OddPaths.Graph.matching_size
#print axioms OddPaths.bounded
#print axioms OddPaths.attained
#print axioms OddPaths.below
#print axioms OddPaths.turn
#print axioms OddPaths.walk_ne
#print axioms OddPaths.walk_inj
#print axioms OddPaths.others_size
#print axioms OddPaths.skip_bij
#print axioms OddPaths.walk_step
#print axioms OddPaths.walk_link
#print axioms OddPaths.arc_inj
#print axioms OddPaths.step_iff
#print axioms OddPaths.cycle_adj
#print axioms OddPaths.cycle_size
#print axioms OddPaths.chosen_mem
#print axioms OddPaths.chosen_eq
#print axioms OddPaths.chosen_inj
#print axioms OddPaths.selected
#print axioms OddPaths.pick_count
#print axioms OddPaths.config_count
#print axioms OddPaths.distinguish
#print axioms OddPaths.projection
#print axioms OddPaths.omitted
#print axioms OddPaths.extract
#print axioms OddPaths.exact_count
#print axioms OddPaths.sum_alt
#print axioms OddPaths.prod_alt
#print axioms OddPaths.adjacent_product
#print axioms OddPaths.parts_sum
#print axioms OddPaths.parts_prod
#print axioms OddPaths.rotate_sum
#print axioms OddPaths.construction_size
#print axioms OddPaths.construction_count
#print axioms OddPaths.Graph.join_size
#print axioms OddPaths.Graph.join_left
#print axioms OddPaths.Graph.join_copies
#print axioms OddPaths.monotone
#print axioms OddPaths.lower
#print axioms OddPaths.all_sizes
#print axioms OddPaths.Smooth.sum_split
#print axioms OddPaths.Smooth.term_split
#print axioms OddPaths.Smooth.prod_step
#print axioms OddPaths.Smooth.improve
#print axioms OddPaths.Smooth.move
#print axioms OddPaths.Smooth.coordinate
#print axioms OddPaths.Smooth.maximum
#print axioms OddPaths.first_next
#print axioms OddPaths.which_bij
#print axioms OddPaths.sum_pair
#print axioms OddPaths.prod_pair
#print axioms OddPaths.pair_identity
#print axioms OddPaths.replace_pair
#print axioms OddPaths.pairing_bound
#print axioms OddPaths.optimal
#print axioms OddPaths.alternating_best
#print axioms OddPaths.Smooth.forced
#print axioms OddPaths.forced_pair
#print axioms OddPaths.alternating_only
#print axioms OddPaths.scale
#print axioms OddPaths.ratio
#print axioms OddPaths.fails
#print axioms OddPaths.counterexample
#print axioms OddPaths.nine

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["PathGraph", "Cycle", "Smoothing", "ChoiceSet", "Enumeration", "Alternating", "Optimal", "Padding", "Rigidity", "Refutation"]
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
