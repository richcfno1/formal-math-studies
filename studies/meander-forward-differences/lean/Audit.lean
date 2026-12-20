import Average
import Source
import Variance
import Domination
import Hankel
import Threshold
import Initial
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Zhao
#print Zhao.V
#print Zhao.mean
#print Zhao.moment
#print Zhao.Source
#print Zhao.X
#print Zhao.delta
#print Zhao.weight
#print Zhao.W
#print Zhao.canonical
#print Zhao.test
#print Zhao.normalized
#print Zhao.degree
#print Zhao.ready
#print Zhao.WeakFrom
#print Zhao.StrictFrom
#print Zhao.tab
#print Zhao.four
#check Zhao.moment_next
#check Zhao.moment_bound
#check Zhao.primitive_deriv
#check Zhao.canonical_source
#check Zhao.source_unique
#check Zhao.representation
#check Zhao.coercive
#check Zhao.dominates
#check Zhao.integrated
#check Zhao.quadratic_pos
#check Zhao.hankel_pos
#check Zhao.uniform
#check Zhao.threshold
#check Zhao.all_orders
#check Zhao.eventual
#check Zhao.checked_steps
#check Zhao.checked_signs
#check Zhao.table_ok
#check Zhao.initial
#check Zhao.obstruction
#check Zhao.sharp
#check Zhao.classification
#check Zhao.conjecture_one
#print axioms Zhao.rangeV
#print axioms Zhao.mean_congr
#print axioms Zhao.mean_const
#print axioms Zhao.mean_mul
#print axioms Zhao.mean_add
#print axioms Zhao.mean_sub
#print axioms Zhao.mean_mono
#print axioms Zhao.moment_zero
#print axioms Zhao.moment_next
#print axioms Zhao.moment_bound
#print axioms Zhao.moment_pos
#print axioms Zhao.primitive_deriv
#print axioms Zhao.W_recur
#print axioms Zhao.W_one
#print axioms Zhao.W_two
#print axioms Zhao.canonical_source
#print axioms Zhao.source_unique
#print axioms Zhao.weight_step
#print axioms Zhao.representation
#print axioms Zhao.ratio_range
#print axioms Zhao.var_value
#print axioms Zhao.var_bound
#print axioms Zhao.test_bound
#print axioms Zhao.test_lower
#print axioms Zhao.test_moment
#print axioms Zhao.coercive
#print axioms Zhao.scale
#print axioms Zhao.upper_end
#print axioms Zhao.positive_side
#print axioms Zhao.small_side
#print axioms Zhao.dominates
#print axioms Zhao.integrated
#print axioms Zhao.quadratic_pos
#print axioms Zhao.W_pos
#print axioms Zhao.square_eval
#print axioms Zhao.hankel_pos
#print axioms Zhao.StrictFrom.weak
#print axioms Zhao.uniform
#print axioms Zhao.ready_step
#print axioms Zhao.threshold
#print axioms Zhao.all_orders
#print axioms Zhao.eventual
#print axioms Zhao.checked_steps
#print axioms Zhao.checked_signs
#print axioms Zhao.table_ok
#print axioms Zhao.table_four
#print axioms Zhao.initial
#print axioms Zhao.obstruction
#print axioms Zhao.sharp
#print axioms Zhao.classification
#print axioms Zhao.conjecture_one

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Average", "Source", "Variance", "Domination", "Hankel", "Threshold", "Initial", "Zhao"]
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
