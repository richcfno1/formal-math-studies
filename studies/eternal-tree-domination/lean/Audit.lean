import FourPoint
import Guards
import Packing
import Rotation
import Transfer
import Equality
import Parity
import Spider
import Arms
import Examples
import Clipped
import Unbounded
import Answer
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Definitions

#print Guards.Covers
#print Guards.Shift
#print Guards.Adjacent
#print Guards.Responses
#print Guards.Served
#print Guards.Static
#print Guards.Schedule
#print Guards.Live
#print Guards.Strategy
#print Guards.Family
#print Guards.Kept
#print Guards.Guarded
#print Guards.Pairs
#print Guards.gamma
#print Guards.offline
#print Guards.online
#print Guards.BallCover
#print Guards.Separated
#print Guards.Partition
#print Guards.Short
#print Guards.Claim
#print Guards.Conjecture82
#print Guards.GameConjecture
#check Guards.counterexample
#check Guards.game_counterexample
#check Guards.literal_failure
#check Guards.online_iff
#check Guards.guarded_iff
#check Guards.classification
#check Guards.partition_iff
#check Guards.doubled
#check Guards.half_upper
#check Guards.three
#check Guards.Spider.ray
#check Guards.Spider.tripod
#check Guards.Uneven.tree_net
#check Guards.Uneven.unbounded
#check Guards.minimum_set
#check Guards.strategy_iff
#check Guards.source_iff
#print axioms Guards.triangle
#print axioms Guards.step
#print axioms Guards.cut
#print axioms Guards.closer
#print axioms Guards.opposite
#print axioms Guards.four
#print axioms Guards.live_covers
#print axioms Guards.live_served
#print axioms Guards.schedule_of_strategy
#print axioms Guards.pairs_of_strategy
#print axioms Guards.static_of_schedule
#print axioms Guards.static_of_pairs
#print axioms Guards.all_strategy
#print axioms Guards.has_static
#print axioms Guards.has_schedule
#print axioms Guards.has_strategy
#print axioms Guards.gamma_spec
#print axioms Guards.offline_spec
#print axioms Guards.online_spec
#print axioms Guards.gamma_le
#print axioms Guards.offline_le
#print axioms Guards.online_le
#print axioms Guards.gamma_le_offline
#print axioms Guards.offline_le_online
#print axioms Guards.gamma_le_online
#print axioms Guards.disjoint
#print axioms Guards.matching
#print axioms Guards.pack_le
#print axioms Guards.packing_bound
#print axioms Guards.aligned
#print axioms Guards.center
#print axioms Guards.greedy
#print axioms Guards.maximum
#print axioms Guards.far
#print axioms Guards.propagate
#print axioms Guards.crosses
#print axioms Guards.closed
#print axioms Guards.impossible
#print axioms Guards.in_slot
#print axioms Guards.short
#print axioms Guards.complete
#print axioms Guards.patrol
#print axioms Guards.pair_iff
#print axioms Guards.pair_strategy
#print axioms Guards.classification
#print axioms Guards.arbitrary
#print axioms Guards.partition_iff
#print axioms Guards.half_upper
#print axioms Guards.parity
#print axioms Guards.inject
#print axioms Guards.even
#print axioms Guards.doubled
#print axioms Guards.Spider.rises
#print axioms Guards.Spider.distinct
#print axioms Guards.Spider.edge
#print axioms Guards.Spider.reaches
#print axioms Guards.Spider.connected
#print axioms Guards.Spider.isTree
#print axioms Guards.Spider.change_one
#print axioms Guards.Spider.lipschitz
#print axioms Guards.Spider.lower
#print axioms Guards.Spider.radius
#print axioms Guards.Spider.size
#print axioms Guards.Spider.diameter
#print axioms Guards.Spider.along
#print axioms Guards.Spider.length
#print axioms Guards.Spider.ends
#print axioms Guards.Spider.outer
#print axioms Guards.Spider.half_cover
#print axioms Guards.Spider.half
#print axioms Guards.bridge
#print axioms Guards.prepare
#print axioms Guards.rotation
#print axioms Guards.three
#print axioms Guards.Spider.ray_diam
#print axioms Guards.Spider.ray
#print axioms Guards.Spider.first_step
#print axioms Guards.Spider.tripod
#print axioms Guards.restriction
#print axioms Guards.Uneven.reaches_hub
#print axioms Guards.Uneven.joined
#print axioms Guards.Uneven.tree_net
#print axioms Guards.Uneven.distance
#print axioms Guards.Uneven.spread
#print axioms Guards.Uneven.many
#print axioms Guards.Uneven.apart
#print axioms Guards.Uneven.cover
#print axioms Guards.Uneven.second
#print axioms Guards.Uneven.bounded
#print axioms Guards.Uneven.unbounded
#print axioms Guards.live_kept
#print axioms Guards.guarded_of_strategy
#print axioms Guards.pairs_of_guarded
#print axioms Guards.guarded_iff
#print axioms Guards.literal_failure
#print axioms Guards.online_iff
#print axioms Guards.counterexample
#print axioms Guards.game_counterexample
#print axioms Guards.reorder
#print axioms Guards.responses_iff
#print axioms Guards.source_iff
#print axioms Guards.strategy_iff
#print axioms Guards.set_bound
#print axioms Guards.minimum_set

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["FourPoint", "Guards", "Packing", "Rotation", "Transfer", "Equality", "Parity", "Spider", "Arms", "Examples", "Clipped", "Unbounded", "Answer", "Definitions"]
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
