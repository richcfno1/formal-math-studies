import Detectors
import Sparse
import Reports
import Diameter
import Bipartite
import Lift
import Translation
import Linear
import Routes
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Detect.Graph
#print Detect.Graph.Cubic
#print Detect.Graph.Bip
#print Detect.Graph.Linear
#print Detect.Graph.seen
#print Detect.Graph.diff
#print Detect.Graph.DET
#print Detect.Graph.Minimum
#print Detect.Graph.Report
#print Detect.Graph.Reliable
#print Detect.Graph.Permits
#print Detect.Graph.Sparse
#print Detect.Graph.Four
#print Detect.Graph.Walk
#print Detect.Graph.DiameterLE
#print Detect.Graph.Meets
#print Detect.Proposed
#print Detect.Lift.shift
#print Detect.Lift.offsets
#print Detect.Lift.neighbors
#print Detect.Lift.net
#check Detect.counterexample
#check Detect.numbered
#check Detect.obstruction
#check Detect.fraction
#check Detect.Lift.cubic
#check Detect.Lift.bip
#check Detect.Lift.linear
#check Detect.Lift.size
#check Detect.Lift.diameter
#check Detect.Lift.minimum
#check Detect.Lift.opt_iff
#check Detect.Lift.count
#check Detect.Graph.reports_iff
#check Detect.Graph.characterization
#check Detect.Graph.permitted
#check Detect.Graph.one_each
#check Detect.Graph.extremal
#check Detect.Graph.optimal_iff
#check Detect.Graph.stable
#print axioms Detect.Graph.mem_diff
#print axioms Detect.Graph.Four.flip
#print axioms Detect.Graph.Four.short
#print axioms Detect.Graph.Cubic.neighbor
#print axioms Detect.Graph.DET.linear
#print axioms Detect.Graph.DET.shared
#print axioms Detect.Graph.DET.small
#print axioms Detect.Graph.DET.sparse
#print axioms Detect.Graph.Sparse.dominated
#print axioms Detect.Graph.missing
#print axioms Detect.Graph.Sparse.det
#print axioms Detect.Graph.characterization
#print axioms Detect.Graph.permitted
#print axioms Detect.Graph.overlap
#print axioms Detect.Graph.shared_report
#print axioms Detect.Graph.reports_iff
#print axioms Detect.Graph.Four.walk
#print axioms Detect.Graph.two_steps
#print axioms Detect.Graph.Four.same
#print axioms Detect.Graph.short
#print axioms Detect.Graph.diameter
#print axioms Detect.Graph.complement
#print axioms Detect.Graph.one_each
#print axioms Detect.Graph.big
#print axioms Detect.Graph.omit_two
#print axioms Detect.Graph.omit_three
#print axioms Detect.Graph.extremal
#print axioms Detect.Graph.optimal_iff
#print axioms Detect.Lift.arithmetic
#print axioms Detect.Lift.jump_iff
#print axioms Detect.Lift.reverse
#print axioms Detect.Lift.cubic
#print axioms Detect.Lift.bip
#print axioms Detect.Lift.size
#print axioms Detect.Lift.around
#print axioms Detect.Lift.jump_move
#print axioms Detect.Lift.move_edge
#print axioms Detect.Lift.four_move
#print axioms Detect.Lift.injective
#print axioms Detect.Lift.zero_shift
#print axioms Detect.Lift.zero_start
#print axioms Detect.Lift.return_start
#print axioms Detect.Lift.seams
#print axioms Detect.Lift.linear
#print axioms Detect.Lift.routes
#print axioms Detect.Lift.step
#print axioms Detect.Lift.zero_four
#print axioms Detect.Lift.close
#print axioms Detect.Lift.diameter
#print axioms Detect.Lift.minimum
#print axioms Detect.Lift.opt_iff
#print axioms Detect.Lift.cover_injective
#print axioms Detect.Lift.count
#print axioms Detect.Graph.stable
#print axioms Detect.fraction
#print axioms Detect.obstruction
#print axioms Detect.counterexample
#print axioms Detect.numbered

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Detectors", "Sparse", "Reports", "Diameter", "Bipartite", "Lift", "Translation", "Linear", "Routes", "Answer"]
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
