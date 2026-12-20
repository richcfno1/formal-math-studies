import Bijective
import Height
import Descent
import Envelope
import Factorial
import Classical
import Rigidity
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Records
#print Lamont.digits
#print Lamont.value
#print Lamont.product
#print Lamont.height
#print Lamont.absolute
#print Lamont.ordinaryProduct
#print Lamont.ordinaryHeight
#print Lamont.ordinary
#print Lamont.cutoff
#print Lamont.commonCutoff
#print Lamont.edge
#check Lamont.correct
#check Lamont.unique
#check Lamont.maximizing
#check Lamont.dominated
#check Lamont.ordinary_dominated
#check Lamont.conjecture7
#check Lamont.unique_base
#check Lamont.table39
#check Lamont.factorial_test
#check Lamont.all_large
#check Lamont.level_bounds
#check Lamont.conjecture8
#check Lamont.zero_level
#check Lamont.simultaneous
#check Lamont.ordinary_ceiling
#check Lamont.conjecture2
#check Lamont.window
#check Lamont.absolute_window
#check Lamont.record_base
#check Lamont.three_points
#print axioms Lamont.split
#print axioms Lamont.digits_step
#print axioms Lamont.correct
#print axioms Lamont.unique
#print axioms Lamont.product_step
#print axioms Lamont.product_small
#print axioms Lamont.product_pos
#print axioms Lamont.product_drop
#print axioms Lamont.small
#print axioms Lamont.step
#print axioms Lamont.dominated
#print axioms Lamont.maximizing
#print axioms Lamont.two_step
#print axioms Lamont.leading
#print axioms Lamont.trailing
#print axioms Lamont.multiple
#print axioms Lamont.full_left
#print axioms Lamont.deep_drop
#print axioms Lamont.relative_drop
#print axioms Lamont.cubic_drop
#print axioms Lamont.unary
#print axioms Lamont.large_gap
#print axioms Lamont.envelope
#print axioms Lamont.absolute_bound
#print axioms Lamont.threshold
#print axioms Lamont.attained
#print axioms Lamont.optimum
#print axioms Lamont.minimum
#print axioms Lamont.unbounded
#print axioms Lamont.conjecture7
#print axioms Lamont.unique_base
#print axioms Lamont.table39
#print axioms Lamont.factorial_test
#print axioms Lamont.all_large
#print axioms Lamont.uniform
#print axioms Lamont.level_bounds
#print axioms Lamont.conjecture8
#print axioms Lamont.zero_level
#print axioms Lamont.ordinary_drop
#print axioms Lamont.ordinary_dominated
#print axioms Lamont.ordinary_two
#print axioms Lamont.ordinary_full
#print axioms Lamont.simultaneous
#print axioms Lamont.ordinary_ceiling
#print axioms Lamont.conjecture2
#print axioms Lamont.corner
#print axioms Lamont.gap_ratio
#print axioms Lamont.short_word
#print axioms Lamont.edge_high
#print axioms Lamont.edge_necessary
#print axioms Lamont.window
#print axioms Lamont.absolute_window
#print axioms Lamont.deep_chain
#print axioms Lamont.small_bases
#print axioms Lamont.record_short
#print axioms Lamont.record_base
#print axioms Lamont.three_points

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Bijective", "Height", "Descent", "Envelope", "Factorial", "Classical", "Rigidity", "Records"]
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
