import Journal
import Paths3
import Triples
import Bipart
import Weights
import Sides
import Gap
import Fan
import Shape
import Model
import Rigidity
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Sharp
#print Zagreb.conn
#print Zagreb.ZC2
#print Zagreb.hasMatching
#print Zagreb.matchingNumber
#print Zagreb.figure
#print Zagreb.excess
#print Zagreb.core
#print Zagreb.bound
#print Zagreb.cut
#print Zagreb.walks3
#print Zagreb.squares
#print Zagreb.joined
#print Zagreb.model
#print Zagreb.L
#print Zagreb.R
#print Zagreb.partner
#print Zagreb.spider
#check Zagreb.triple_sum
#check Zagreb.moment_loss
#check Zagreb.upper
#check Zagreb.max_of_centre
#check Zagreb.two_orders
#check Zagreb.rigid
#check Zagreb.all_orders
#check Zagreb.classification
#check Zagreb.first
#check Zagreb.second
#print axioms Zagreb.path2_ne
#print axioms Zagreb.path2_unique
#print axioms Zagreb.path3_unique
#print axioms Zagreb.conn_sum
#print axioms Zagreb.adjacent_walks
#print axioms Zagreb.walks_le
#print axioms Zagreb.cut_swap
#print axioms Zagreb.cut_disjoint
#print axioms Zagreb.cut_card
#print axioms Zagreb.tree_cut
#print axioms Zagreb.sum_excess
#print axioms Zagreb.no_leaf_pair
#print axioms Zagreb.hit_count
#print axioms Zagreb.matching_left
#print axioms Zagreb.matching_core
#print axioms Zagreb.sum_neigh
#print axioms Zagreb.reflect
#print axioms Zagreb.half
#print axioms Zagreb.three_kernel
#print axioms Zagreb.triple_sum
#print axioms Zagreb.weight_identity
#print axioms Zagreb.moment_bound
#print axioms Zagreb.sum_core
#print axioms Zagreb.core_size
#print axioms Zagreb.core_pos
#print axioms Zagreb.excess_split
#print axioms Zagreb.square_bound
#print axioms Zagreb.moment_loss
#print axioms Zagreb.even_gap
#print axioms Zagreb.sharp_side
#print axioms Zagreb.upper
#print axioms Zagreb.centre_of_max
#print axioms Zagreb.cut_from_centre
#print axioms Zagreb.left_leaves
#print axioms Zagreb.right_twigs
#print axioms Zagreb.figure_of_centre
#print axioms Zagreb.max_of_centre
#print axioms Zagreb.two_orders
#print axioms Zagreb.size_nodes
#print axioms Zagreb.model_cut
#print axioms Zagreb.central_degree
#print axioms Zagreb.endpoint_degree
#print axioms Zagreb.model_tree
#print axioms Zagreb.model_match
#print axioms Zagreb.assembled
#print axioms Zagreb.enumerate_right
#print axioms Zagreb.rigid
#print axioms Zagreb.all_orders
#print axioms Zagreb.classification
#print axioms Zagreb.first
#print axioms Zagreb.second

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Journal", "Paths3", "Triples", "Bipart", "Weights", "Sides", "Gap", "Fan", "Shape", "Model", "Rigidity", "Sharp"]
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
