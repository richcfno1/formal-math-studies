import Graph
import Scores
import Move
import Gain
import Fan
import Local
import Witness
import Ordinary
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Source

#print Scatter.Graph
#print Scatter.Graph.adj
#print Scatter.Graph.Reach
#print Scatter.Graph.Cluster
#print Scatter.Graph.Clique
#print Scatter.Graph.Connected
#print Scatter.Graph.Admissible
#print Scatter.Graph.Cut
#print Scatter.Graph.Pack
#print Scatter.Graph.cc
#print Scatter.Graph.remain
#print Scatter.Graph.survive
#print Scatter.Graph.score
#print Scatter.Graph.Opt
#print Scatter.Graph.NIS
#print Scatter.Graph.VNS
#print Scatter.printed
#print Scatter.first
#print Scatter.second
#print Scatter.claim
#print Scatter.Conjecture
#print Scatter.Wheels.fan
#check Scatter.counterexample
#check Scatter.vacuous
#check Scatter.ceilRoot_spec
#check Scatter.branch_two
#check Scatter.other_branch
#check Scatter.all_orders
#check Scatter.Graph.exists_values
#check Scatter.Graph.Opt.unique
#check Scatter.Graph.representatives
#check Scatter.Graph.repair
#check Scatter.Graph.lower
#check Scatter.Graph.gain
#check Scatter.Graph.gap
#check Scatter.Wheels.connected
#check Scatter.Wheels.incomplete
#check Scatter.Wheels.nis
#check Scatter.Wheels.vns
#check Scatter.Wheels.sharp
#print axioms Scatter.Graph.Reach.ends
#print axioms Scatter.Graph.Reach.edge
#print axioms Scatter.Graph.Reach.trans
#print axioms Scatter.Graph.Reach.symm
#print axioms Scatter.Graph.Reach.mono
#print axioms Scatter.Graph.Admissible.cut
#print axioms Scatter.Graph.Pack.insert
#print axioms Scatter.Graph.Pack.cover
#print axioms Scatter.Graph.packMax
#print axioms Scatter.Graph.reps_pack
#print axioms Scatter.Graph.representatives
#print axioms Scatter.Graph.Pack.le
#print axioms Scatter.Graph.mem_remain
#print axioms Scatter.Graph.remain_sub
#print axioms Scatter.Graph.remain_union
#print axioms Scatter.Graph.survives
#print axioms Scatter.Graph.survive_empty
#print axioms Scatter.Graph.survive_insert
#print axioms Scatter.Graph.survive_union
#print axioms Scatter.Graph.hasMax
#print axioms Scatter.Graph.Opt.unique
#print axioms Scatter.Graph.Opt.attain
#print axioms Scatter.Graph.components_mono
#print axioms Scatter.Graph.remaining
#print axioms Scatter.Graph.save_component
#print axioms Scatter.Graph.induced_path
#print axioms Scatter.Graph.active_mono
#print axioms Scatter.Graph.drop_three
#print axioms Scatter.Graph.lost
#print axioms Scatter.Graph.move
#print axioms Scatter.Graph.repair
#print axioms Scatter.Graph.exists_values
#print axioms Scatter.Graph.lower
#print axioms Scatter.Graph.gain
#print axioms Scatter.Graph.neighbor
#print axioms Scatter.Graph.used
#print axioms Scatter.Graph.gap
#print axioms Scatter.Wheels.flip
#print axioms Scatter.Wheels.local_path
#print axioms Scatter.Wheels.local_clique
#print axioms Scatter.Wheels.target
#print axioms Scatter.Wheels.universal
#print axioms Scatter.Wheels.same
#print axioms Scatter.Wheels.connected
#print axioms Scatter.Wheels.incomplete
#print axioms Scatter.Wheels.size
#print axioms Scatter.Wheels.no_hub
#print axioms Scatter.Wheels.hub_destroyed
#print axioms Scatter.Wheels.branch
#print axioms Scatter.Wheels.decompose
#print axioms Scatter.Wheels.member
#print axioms Scatter.Wheels.two_centers
#print axioms Scatter.Wheels.same_row
#print axioms Scatter.Wheels.score_cap
#print axioms Scatter.Wheels.strip_mem
#print axioms Scatter.Wheels.strip_size
#print axioms Scatter.Wheels.strip_rep
#print axioms Scatter.Wheels.plan_non
#print axioms Scatter.Wheels.plan_left
#print axioms Scatter.Wheels.plan_legal
#print axioms Scatter.Wheels.nis
#print axioms Scatter.Wheels.three
#print axioms Scatter.Wheels.budget
#print axioms Scatter.Wheels.vns
#print axioms Scatter.Wheels.sharp
#print axioms Scatter.ceilRoot_spec
#print axioms Scatter.floors
#print axioms Scatter.vacuous
#print axioms Scatter.nonsquare
#print axioms Scatter.defeats
#print axioms Scatter.all_orders
#print axioms Scatter.roots
#print axioms Scatter.branch_two
#print axioms Scatter.counterexample
#print axioms Scatter.other_branch

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Graph", "Scores", "Move", "Gain", "Fan", "Local", "Witness", "Ordinary", "Source"]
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
