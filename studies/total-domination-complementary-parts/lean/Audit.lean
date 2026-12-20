import Total
import Pivot
import LocalRigidity
import Orientation
import Crossing
import Partition
import Bound
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Equality

#print DeltaTotal.Graph
#print DeltaTotal.Graph.Live
#print DeltaTotal.Graph.Covers
#print DeltaTotal.Graph.possible
#print DeltaTotal.Graph.cost
#print DeltaTotal.Graph.degree
#print DeltaTotal.Graph.delta
#print DeltaTotal.Graph.k
#print DeltaTotal.Graph.gamma
#print DeltaTotal.Conjecture4
#print DeltaTotal.Matching
#print DeltaTotal.Opposite
#print DeltaTotal.Partners
#print DeltaTotal.Shared
#print DeltaTotal.Closed
#print DeltaTotal.Pattern
#check DeltaTotal.chen
#check DeltaTotal.equality
#check DeltaTotal.Partners.bound
#check DeltaTotal.Partners.equality
#check DeltaTotal.Partners.no_shared
#print axioms DeltaTotal.Graph.ne
#print axioms DeltaTotal.Graph.mem_hits
#print axioms DeltaTotal.Graph.cost_le
#print axioms DeltaTotal.Graph.Live.small
#print axioms DeltaTotal.Graph.Live.bound
#print axioms DeltaTotal.Graph.Live.minimizer
#print axioms DeltaTotal.Graph.Covers.union
#print axioms DeltaTotal.Graph.Live.subadd
#print axioms DeltaTotal.Graph.Live.extend
#print axioms DeltaTotal.Graph.Live.two
#print axioms DeltaTotal.Opposite.flip
#print axioms DeltaTotal.Tight.flip
#print axioms DeltaTotal.Opposite.either
#print axioms DeltaTotal.Opposite.exclusive
#print axioms DeltaTotal.Opposite.inside
#print axioms DeltaTotal.Universal.low
#print axioms DeltaTotal.Opposite.pivot
#print axioms DeltaTotal.center
#print axioms DeltaTotal.overlapG
#print axioms DeltaTotal.overlapH
#print axioms DeltaTotal.second
#print axioms DeltaTotal.Opposite.bound
#print axioms DeltaTotal.unique_second
#print axioms DeltaTotal.Tight.size
#print axioms DeltaTotal.Graph.Live.isolated_choice
#print axioms DeltaTotal.Heavy.other
#print axioms DeltaTotal.Tight.limited
#print axioms DeltaTotal.Tight.joined
#print axioms DeltaTotal.Tight.unique
#print axioms DeltaTotal.Tight.sparse_other
#print axioms DeltaTotal.Tight.sparse
#print axioms DeltaTotal.Sparse.pair
#print axioms DeltaTotal.Sparse.low
#print axioms DeltaTotal.Tight.orient
#print axioms DeltaTotal.Tight.universal
#print axioms DeltaTotal.Tight.sides
#print axioms DeltaTotal.Side.dense_choice
#print axioms DeltaTotal.Side.thin_choice
#print axioms DeltaTotal.Separated.swap
#print axioms DeltaTotal.Separated.no_common
#print axioms DeltaTotal.Side.cross_cover
#print axioms DeltaTotal.Side.incompatible
#print axioms DeltaTotal.Tight.forbid
#print axioms DeltaTotal.key
#print axioms DeltaTotal.mem_part
#print axioms DeltaTotal.in_own
#print axioms DeltaTotal.nonempty
#print axioms DeltaTotal.blocks_all
#print axioms DeltaTotal.blocks_insert
#print axioms DeltaTotal.sum_card
#print axioms DeltaTotal.Graph.Live.blocks_le
#print axioms DeltaTotal.Graph.Live.upper
#print axioms DeltaTotal.Closed.exact
#print axioms DeltaTotal.Closed.inside
#print axioms DeltaTotal.Closed.outside
#print axioms DeltaTotal.Graph.Live.separated
#print axioms DeltaTotal.sum_limit
#print axioms DeltaTotal.Partners.budgets
#print axioms DeltaTotal.Partners.bound
#print axioms DeltaTotal.Partners.parts
#print axioms DeltaTotal.Partners.no_shared
#print axioms DeltaTotal.Partners.closed
#print axioms DeltaTotal.delta_partners
#print axioms DeltaTotal.delta_shared
#print axioms DeltaTotal.keys_degree
#print axioms DeltaTotal.chen
#print axioms DeltaTotal.Closed.two
#print axioms DeltaTotal.Closed.forced
#print axioms DeltaTotal.Closed.local_tight
#print axioms DeltaTotal.Partners.equality
#print axioms DeltaTotal.equality

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Total", "Pivot", "LocalRigidity", "Orientation", "Crossing", "Partition", "Bound", "Equality"]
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
