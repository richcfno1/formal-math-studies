import Basis
import Interval
import Descent
import Binary
import Order
import Finite
import Band
import Cones
import Example
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Correction
open FibTrees

#print FibTrees.Point
#print FibTrees.L
#print FibTrees.R
#print FibTrees.l
#print FibTrees.r
#print FibTrees.up
#print FibTrees.down
#print FibTrees.Node
#print FibTrees.hop
#print FibTrees.walk
#print FibTrees.tree
#print FibTrees.Sub
#print FibTrees.Path
#print FibTrees.val
#print FibTrees.cap
#print FibTrees.Inside
#print FibTrees.pivot
#print FibTrees.O
#print FibTrees.E
#print FibTrees.height
#print FibTrees.build
#print FibTrees.addr
#print FibTrees.Common
#print FibTrees.Least
#print FibTrees.Minimal
#print FibTrees.Conjecture
#print FibTrees.dual
#print FibTrees.Band
#print FibTrees.rail
#print FibTrees.gate
#print FibTrees.stem
#print FibTrees.tailCode
#print FibTrees.A
#print FibTrees.B
#print FibTrees.C
#print FibTrees.D
#print FibTrees.leftRay
#print FibTrees.entry
#print FibTrees.candidate
#check FibTrees.sub_walk
#check FibTrees.correspondence
#check FibTrees.val_L
#check FibTrees.val_R
#check FibTrees.directions
#check FibTrees.toward
#check FibTrees.coding
#check FibTrees.unique_code
#check FibTrees.sub_prefix
#check FibTrees.sub_refl
#check FibTrees.sub_trans
#check FibTrees.sub_anti
#check FibTrees.compare_iff
#check FibTrees.least_iff
#check FibTrees.obstruction
#check FibTrees.journal
#check FibTrees.intervals
#check FibTrees.gate_code
#check FibTrees.description
#check FibTrees.all_minimal
#check FibTrees.many_minima
#check FibTrees.no_least
#check FibTrees.witness
#check FibTrees.entry_code
#check FibTrees.cones_example
#check FibTrees.exactly
#check FibTrees.infinitely_many
#check FibTrees.printed_minima
#check FibTrees.printed_failure
#check FibTrees.conditional_failure
#print axioms FibTrees.down_up
#print axioms FibTrees.up_down
#print axioms FibTrees.trans
#print axioms FibTrees.step
#print axioms FibTrees.first
#print axioms FibTrees.lastStep
#print axioms FibTrees.walk_append
#print axioms FibTrees.sub_walk
#print axioms FibTrees.macro_step
#print axioms FibTrees.path_walk
#print axioms FibTrees.missing
#print axioms FibTrees.walk_path
#print axioms FibTrees.correspondence
#print axioms FibTrees.small
#print axioms FibTrees.cap_eq
#print axioms FibTrees.val_o
#print axioms FibTrees.val_e
#print axioms FibTrees.val_pivot
#print axioms FibTrees.middle
#print axioms FibTrees.val_L
#print axioms FibTrees.val_R
#print axioms FibTrees.right_gap
#print axioms FibTrees.left_gap
#print axioms FibTrees.images
#print axioms FibTrees.up_inside
#print axioms FibTrees.preserved
#print axioms FibTrees.directions
#print axioms FibTrees.inside_L
#print axioms FibTrees.inside_R
#print axioms FibTrees.eq_pivot
#print axioms FibTrees.path_build
#print axioms FibTrees.encode
#print axioms FibTrees.build_append
#print axioms FibTrees.nonnegative
#print axioms FibTrees.toward
#print axioms FibTrees.strip_iff
#print axioms FibTrees.built
#print axioms FibTrees.not_pivot
#print axioms FibTrees.same_direction
#print axioms FibTrees.build_inj
#print axioms FibTrees.unique_code
#print axioms FibTrees.coding
#print axioms FibTrees.append_code
#print axioms FibTrees.path_prefix
#print axioms FibTrees.sub_prefix
#print axioms FibTrees.chain_prefix
#print axioms FibTrees.common_inside
#print axioms FibTrees.val_injective
#print axioms FibTrees.on_left
#print axioms FibTrees.on_right
#print axioms FibTrees.left_bound
#print axioms FibTrees.right_bound
#print axioms FibTrees.anti
#print axioms FibTrees.sub_refl
#print axioms FibTrees.sub_trans
#print axioms FibTrees.sub_anti
#print axioms FibTrees.compare_iff
#print axioms FibTrees.least_iff
#print axioms FibTrees.addr_inside
#print axioms FibTrees.obstruction
#print axioms FibTrees.journal
#print axioms FibTrees.dual_L
#print axioms FibTrees.dual_R
#print axioms FibTrees.invariant
#print axioms FibTrees.dual_bound
#print axioms FibTrees.primary_bound
#print axioms FibTrees.box_bound
#print axioms FibTrees.intervals
#print axioms FibTrees.r_band
#print axioms FibTrees.rail_band
#print axioms FibTrees.entrance
#print axioms FibTrees.stem_inside
#print axioms FibTrees.shift
#print axioms FibTrees.stem_code
#print axioms FibTrees.gate_code
#print axioms FibTrees.path_rail
#print axioms FibTrees.path_gate
#print axioms FibTrees.dichotomy
#print axioms FibTrees.prefix_cancel
#print axioms FibTrees.tail_prefix
#print axioms FibTrees.gate_chain
#print axioms FibTrees.gate_injective
#print axioms FibTrees.from_inside
#print axioms FibTrees.gate_inside
#print axioms FibTrees.joint
#print axioms FibTrees.common_gate
#print axioms FibTrees.disjoint
#print axioms FibTrees.description
#print axioms FibTrees.minimal_gate
#print axioms FibTrees.all_minimal
#print axioms FibTrees.many_minima
#print axioms FibTrees.no_least
#print axioms FibTrees.witness
#print axioms FibTrees.address_A
#print axioms FibTrees.B_large
#print axioms FibTrees.above_ray
#print axioms FibTrees.core_rec
#print axioms FibTrees.initial
#print axioms FibTrees.core_code
#print axioms FibTrees.entry_code
#print axioms FibTrees.trails
#print axioms FibTrees.candidate_code
#print axioms FibTrees.candidate_inside
#print axioms FibTrees.candidate_compare
#print axioms FibTrees.ray_path
#print axioms FibTrees.candidate_upper
#print axioms FibTrees.division
#print axioms FibTrees.even_out
#print axioms FibTrees.candidates
#print axioms FibTrees.cones_example
#print axioms FibTrees.minimal_candidate
#print axioms FibTrees.exactly
#print axioms FibTrees.infinitely_many
#print axioms FibTrees.printed_minima
#print axioms FibTrees.printed_failure
#print axioms FibTrees.conditional_failure

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Interval", "Descent", "Binary", "Order", "Finite", "Band", "Cones", "Example", "Correction"]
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
