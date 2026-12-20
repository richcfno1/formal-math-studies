import Cuts
import Pairing
import Parity
import Project
import Blocks
import Weave
import Recut
import Dyadic
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Tangrams
import Interleave
#print Tangrams.EvenCounts
#print Tangrams.HasCuts
#print Tangrams.Free
#print Tangrams.Admits
#print Tangrams.Threshold
#print Tangrams.logTwo
#print Tangrams.Problem1
#print Tangrams.EventualUpper
#print Tangrams.budget
#print Tangrams.Spectrum
#check Tangrams.short_cuts
#check Tangrams.forced
#check Tangrams.obstruction
#check Tangrams.budget_estimate
#check Tangrams.gap_test
#check Tangrams.three_logs
#check Tangrams.dyadic_gap
#check Tangrams.divergence
#check Tangrams.no_eventual_upper
#check Tangrams.problem1_false
#check Tangrams.interleave
#print axioms Tangrams.HasCuts.even
#print axioms Tangrams.HasCuts.mono
#print axioms Tangrams.HasCuts.nonempty
#print axioms Tangrams.repeat_parity
#print axioms Tangrams.even_factor
#print axioms Tangrams.pair_off
#print axioms Tangrams.paired
#print axioms Tangrams.move_tags
#print axioms Tangrams.double_join
#print axioms Tangrams.tabulate
#print axioms Tangrams.chunks
#print axioms Tangrams.chunks_length
#print axioms Tangrams.blocked
#print axioms Tangrams.split_length
#print axioms Tangrams.split_join
#print axioms Tangrams.split_flat
#print axioms Tangrams.split_no_nil
#print axioms Tangrams.recut
#print axioms Tangrams.residual_even
#print axioms Tangrams.make_cuts
#print axioms Tangrams.short_cuts
#print axioms Tangrams.forced
#print axioms Tangrams.obstruction
#print axioms Tangrams.budget_estimate
#print axioms Tangrams.gap_test
#print axioms Tangrams.height
#print axioms Tangrams.coarse_bound
#print axioms Tangrams.fine_bound
#print axioms Tangrams.logTwo_upper
#print axioms Tangrams.floor_large
#print axioms Tangrams.three_logs
#print axioms Tangrams.dyadic_gap
#print axioms Tangrams.divergence
#print axioms Tangrams.no_eventual_upper
#print axioms Tangrams.problem1_false
#print axioms Tangrams.kept_join
#print axioms Tangrams.kept_perm
#print axioms Tangrams.HasCuts.projects
#print axioms Tangrams.HasCuts.even_length
#print axioms Tangrams.HasCuts.projection_even
#print axioms Tangrams.Free.rename
#print axioms Tangrams.no_right
#print axioms Tangrams.no_left
#print axioms Tangrams.recover
#print axioms Tangrams.two_tracks
#print axioms Tangrams.take_balance
#print axioms Tangrams.prefix_balance
#print axioms Tangrams.equal_tracks
#print axioms Tangrams.exact_length
#print axioms Tangrams.weave_free
#print axioms Tangrams.interleave

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Cuts", "Pairing", "Parity", "Project", "Blocks", "Weave", "Recut", "Interleave", "Dyadic", "Tangrams"]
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
