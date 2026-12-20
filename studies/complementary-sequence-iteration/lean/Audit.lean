import Complement
import Iteration
import Window
import Stages
import Counterexample
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Convex
#print Wu.Valid
#print Wu.omitted
#print Wu.countB
#print Wu.countP
#print Wu.Target
#print Wu.step
#print Wu.walk
#print Wu.done
#print Wu.first
#print Wu.gate
#print Wu.radius
#print Wu.stop
#print Wu.stage
#print Wu.sparse
#print Wu.available
#print Wu.witness
#print Wu.Faster
#print Wu.bound
#print Wu.ConvexGaps
#check Wu.rank
#check Wu.omitted_index
#check Wu.bracket
#check Wu.Target.unique
#check Wu.converges
#check Wu.stopping
#check Wu.exact_window
#check Wu.sparse_gaps
#check Wu.sparse_available
#check Wu.universal
#check Wu.refute
#check Wu.chord
#check Wu.convex_at
#check Wu.convex_bound
#check Wu.convex_wu
#print axioms Wu.count_sum
#print axioms Wu.count_mono
#print axioms Wu.rank
#print axioms Wu.index_le
#print axioms Wu.omitted_index
#print axioms Wu.Target.balance
#print axioms Wu.Target.left
#print axioms Wu.bracket
#print axioms Wu.Target.before
#print axioms Wu.Target.unique
#print axioms Wu.walk_next
#print axioms Wu.walks_mono
#print axioms Wu.walk_le
#print axioms Wu.done_iff
#print axioms Wu.done_mono
#print axioms Wu.first_succ
#print axioms Wu.running
#print axioms Wu.converges
#print axioms Wu.radius_next
#print axioms Wu.error_iff
#print axioms Wu.stopping
#print axioms Wu.geom_pos
#print axioms Wu.geom_lt
#print axioms Wu.geom_ge
#print axioms Wu.exact_radius
#print axioms Wu.exact_window
#print axioms Wu.stop_big
#print axioms Wu.stop_inc
#print axioms Wu.stop_covers
#print axioms Wu.stage_le
#print axioms Wu.stage_mono
#print axioms Wu.stop_last
#print axioms Wu.base_mono
#print axioms Wu.sparse_pos
#print axioms Wu.sparse_major
#print axioms Wu.sparse_step
#print axioms Wu.sparse_double
#print axioms Wu.sparse_valid
#print axioms Wu.sparse_gaps
#print axioms Wu.sparse_end
#print axioms Wu.countP_next
#print axioms Wu.target_exists
#print axioms Wu.sparse_available
#print axioms Wu.witness_large
#print axioms Wu.witness_exact
#print axioms Wu.witness_increasing
#print axioms Wu.universal
#print axioms Wu.fast_cubic
#print axioms Wu.refute
#print axioms Wu.upper_chord
#print axioms Wu.lower_chord
#print axioms Wu.chord
#print axioms Wu.radius_growth
#print axioms Wu.convex_at
#print axioms Wu.convex_bound
#print axioms Wu.convex_wu

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Complement", "Iteration", "Window", "Stages", "Counterexample", "Convex"]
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
