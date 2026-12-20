import RandomWalk
import Dirichlet
import Graft
import Flow
import Bridge
import Gain
import Labels
import Monotonicity
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Trajectory

#print Broom.Graph
#print Broom.Connected
#print Broom.deg
#print Broom.survive
#print Broom.trunc
#print Broom.H
#print Broom.paths
#print Broom.prob
#print Broom.stopped
#print Broom.mean
#print Broom.lap
#print Broom.graft
#print Broom.link
#print Broom.K
#print Broom.diff
#print Broom.J
#print Broom.HT
#print Broom.edge
#print Broom.broom
#print Broom.path
#print Broom.unordered
#print Broom.index
#check Broom.gain
#check Broom.increment
#check Broom.conjecture
#check Broom.expectation
#check Broom.literal
#print axioms Broom.deg_pos
#print axioms Broom.survive_nn
#print axioms Broom.trunc_mono
#print axioms Broom.trunc_self
#print axioms Broom.trunc_step
#print axioms Broom.bounded
#print axioms Broom.converges
#print axioms Broom.self
#print axioms Broom.first_step
#print axioms Broom.mass_lower
#print axioms Broom.flux
#print axioms Broom.at_root
#print axioms Broom.maximum
#print axioms Broom.shift
#print axioms Broom.graft_connected
#print axioms Broom.graft_core
#print axioms Broom.graft_pivot
#print axioms Broom.graft_leaf
#print axioms Broom.current
#print axioms Broom.leaf
#print axioms Broom.pivot
#print axioms Broom.core
#print axioms Broom.via_root
#print axioms Broom.outside
#print axioms Broom.inward
#print axioms Broom.core_lap
#print axioms Broom.unchanged
#print axioms Broom.outbound_D
#print axioms Broom.payment
#print axioms Broom.outbound_L
#print axioms Broom.towards_D
#print axioms Broom.towards_L
#print axioms Broom.from_L
#print axioms Broom.leaves
#print axioms Broom.d_CC
#print axioms Broom.d_CD
#print axioms Broom.d_CL
#print axioms Broom.d_DL
#print axioms Broom.d_LL
#print axioms Broom.block_sum
#print axioms Broom.gain
#print axioms Broom.Relabel.tail
#print axioms Broom.Relabel.hit
#print axioms Broom.Relabel.index
#print axioms Broom.literal_HT
#print axioms Broom.path_connected
#print axioms Broom.graft_broom
#print axioms Broom.broom_connected
#print axioms Broom.increment
#print axioms Broom.increase
#print axioms Broom.monotone
#print axioms Broom.conjecture
#print axioms Broom.all_paths
#print axioms Broom.prob_nn
#print axioms Broom.weighted
#print axioms Broom.total_prob
#print axioms Broom.finite_mean
#print axioms Broom.expectation
#print axioms Broom.literal
#check Broom.K_self
#print axioms Broom.K_self

#check Broom.Relabel.connected
#print axioms Broom.Relabel.connected

#check Broom.Relabel.degree
#print axioms Broom.Relabel.degree

#check Broom.Relabel.neighbor
#print axioms Broom.Relabel.neighbor

#check Broom.broom_mem
#print axioms Broom.broom_mem

#check Broom.d_DD
#print axioms Broom.d_DD

#check Broom.flip
#print axioms Broom.flip

#check Broom.graft_mem
#print axioms Broom.graft_mem

#check Broom.max_gain
#print axioms Broom.max_gain

#check Broom.number
#print axioms Broom.number

#check Broom.on_set
#print axioms Broom.on_set

#check Broom.paths_sum
#print axioms Broom.paths_sum

#check Broom.raw
#print axioms Broom.raw

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["RandomWalk", "Dirichlet", "Graft", "Flow", "Bridge", "Gain", "Labels", "Monotonicity", "Trajectory"]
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
