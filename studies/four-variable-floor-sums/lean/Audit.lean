import Differences
import Slope
import Hinges
import Energy
import Reduce
import Shape
import Classify
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Four
#print Floors.diff
#print Floors.S
#print Floors.F
#print Floors.E
#print Floors.P
#print Floors.J
#print Floors.U
#print Floors.L
#print Floors.B
#print Floors.totals
#print Floors.Box
#print Floors.side
#print Floors.optimal
#check Floors.four_expansion
#check Floors.identity
#check Floors.reflect
#check Floors.slope_box
#check Floors.pair_bound
#check Floors.high
#check Floors.narrow
#check Floors.classify
#check Floors.sharp_bound
#check Floors.four_conjecture
#check Floors.thirds
#check Floors.attained
#print axioms Floors.F_zero
#print axioms Floors.F_neg
#print axioms Floors.F_step
#print axioms Floors.F_initial
#print axioms Floors.F_period
#print axioms Floors.diff_perm
#print axioms Floors.diff_shift
#print axioms Floors.diff_affine
#print axioms Floors.diff_period
#print axioms Floors.diff_mod
#print axioms Floors.diff_negate
#print axioms Floors.reflect
#print axioms Floors.perm
#print axioms Floors.diff_step
#print axioms Floors.prefix_eq
#print axioms Floors.identity
#print axioms Floors.step_range
#print axioms Floors.slope
#print axioms Floors.slope_box
#print axioms Floors.sort_five
#print axioms Floors.p0
#print axioms Floors.p1
#print axioms Floors.p2
#print axioms Floors.p3
#print axioms Floors.p4
#print axioms Floors.F_hinge
#print axioms Floors.U_rewrite
#print axioms Floors.expand
#print axioms Floors.cap
#print axioms Floors.J_pos
#print axioms Floors.U_pos
#print axioms Floors.pair_bound
#print axioms Floors.singles
#print axioms Floors.B_cases
#print axioms Floors.L_full
#print axioms Floors.high
#print axioms Floors.low_eq
#print axioms Floors.low_est
#print axioms Floors.pair_tail
#print axioms Floors.small_four
#print axioms Floors.narrow
#print axioms Floors.exact_shapes
#print axioms Floors.sort_box
#print axioms Floors.orient
#print axioms Floors.side_perm
#print axioms Floors.side_value
#print axioms Floors.side_forced
#print axioms Floors.boundary
#print axioms Floors.small
#print axioms Floors.classify
#print axioms Floors.maximum
#print axioms Floors.four_expansion
#print axioms Floors.sharp_bound
#print axioms Floors.four_conjecture
#print axioms Floors.thirds
#print axioms Floors.attained

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Differences", "Slope", "Hinges", "Energy", "Reduce", "Shape", "Classify", "Four"]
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
