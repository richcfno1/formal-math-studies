import Digits
import Descent
import Blocks
import Spectrum
import Asymptotic
import Critical
import Powers
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Scales

#print SQ.value
#print SQ.total
#print SQ.Original
#print SQ.Period
#print SQ.LeastPeriod
#print SQ.exponents
#print SQ.critical
#print SQ.TBound
#print SQ.XBound
#print SQ.Copies
#print SQ.xSquares
#print SQ.tSquares
#check SQ.conjecture
#check SQ.integer_max
#check SQ.period_table
#check SQ.square_classification
#check SQ.high_powers
#check SQ.period_limit
#check SQ.sharp_scales

#print axioms SQ.scaled
#print axioms SQ.represents
#print axioms SQ.tail_iff
#print axioms SQ.repr_correct
#print axioms SQ.digits_correct
#print axioms SQ.total_unique
#print axioms SQ.original
#print axioms SQ.digit_rule
#print axioms SQ.x_rule
#print axioms SQ.t_rule
#print axioms SQ.Agree.cut
#print axioms SQ.Agree.edge
#print axioms SQ.t_equal
#print axioms SQ.t_different
#print axioms SQ.x_equal
#print axioms SQ.x_different
#print axioms SQ.interval_residue
#print axioms SQ.t_short
#print axioms SQ.x_short
#print axioms SQ.t_down
#print axioms SQ.x_down
#print axioms SQ.t_local
#print axioms SQ.x_local
#print axioms SQ.blocks
#print axioms SQ.t_block
#print axioms SQ.x_block
#print axioms SQ.Agree.chain
#print axioms SQ.t1
#print axioms SQ.t2
#print axioms SQ.t4
#print axioms SQ.t5
#print axioms SQ.t7
#print axioms SQ.t8
#print axioms SQ.x1
#print axioms SQ.x2
#print axioms SQ.x4
#print axioms SQ.x5
#print axioms SQ.x7
#print axioms SQ.x8
#print axioms SQ.t_bound
#print axioms SQ.x_bound
#print axioms SQ.witness
#print axioms SQ.t_spectrum
#print axioms SQ.x_spectrum
#print axioms SQ.remove_three
#print axioms SQ.scale
#print axioms SQ.scaled_square
#print axioms SQ.t_radius
#print axioms SQ.x_radius
#print axioms SQ.arbitrarily_small_excess
#print axioms SQ.factor_len
#print axioms SQ.least_exists
#print axioms SQ.period_iff
#print axioms SQ.period_table
#print axioms SQ.max_excess
#print axioms SQ.five_example
#print axioms SQ.largest
#print axioms SQ.shallit
#print axioms SQ.fifth_period
#print axioms SQ.period_limit
#print axioms SQ.conjecture
#print axioms SQ.copies_period
#print axioms SQ.integer_max
#print axioms SQ.square_classification
#print axioms SQ.high_powers
#print axioms SQ.t_up
#print axioms SQ.x_up
#print axioms SQ.grow_lower
#print axioms SQ.lift
#print axioms SQ.pigeon
#print axioms SQ.scale_step
#print axioms SQ.t_scale_top
#print axioms SQ.sharp_scales

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Digits", "Descent", "Blocks", "Spectrum", "Asymptotic", "Critical", "Powers", "Scales"]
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
