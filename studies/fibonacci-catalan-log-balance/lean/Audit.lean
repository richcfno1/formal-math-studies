import Shift
import Barriers
import Prefix
import Tail
import Window
import KowitzZhao
import Residual
import Sharp
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Uniform

#print CF.a
#print CF.LogBalanced
#print CF.D
#print CF.B
#print CF.T
#print CF.C
#print CF.defect
#print CF.ShiftRange
#print CF.SmallRange
#check CF.explicit_statement
#check CF.triple
#check CF.normalized
#check CF.window
#check CF.uniform_estimate
#check CF.uniform_limit
#check CF.effective

#print axioms CF.cat_rec
#print axioms CF.T_step
#print axioms CF.T_weight
#print axioms CF.B_zero
#print axioms CF.B_one
#print axioms CF.B_rec
#print axioms CF.a_eq
#print axioms CF.B_four
#print axioms CF.B_five
#print axioms CF.start
#print axioms CF.step
#print axioms CF.barriers
#print axioms CF.shift_growth
#print axioms CF.small_growth
#print axioms CF.suppress
#print axioms CF.remainder
#print axioms CF.pair_window
#print axioms CF.raw_window
#print axioms CF.transfer
#print axioms CF.window
#print axioms CF.sum_acc
#print axioms CF.quick_eq
#print axioms CF.checked
#print axioms CF.prefix_case
#print axioms CF.a_pos
#print axioms CF.roots
#print axioms CF.triple
#print axioms CF.normalized
#print axioms CF.kowitz_zhao
#print axioms CF.explicit_statement
#print axioms CF.residual_rec
#print axioms CF.coefficient
#print axioms CF.fourfold
#print axioms CF.residual
#print axioms CF.twice
#print axioms CF.Δ_eq
#print axioms CF.Δ_bound
#print axioms CF.sharp_shift
#print axioms CF.suppress3
#print axioms CF.remainder3
#print axioms CF.transfer3
#print axioms CF.difference_band
#print axioms CF.uniform_estimate
#print axioms CF.uniform_limit
#print axioms CF.effective

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Shift", "Barriers", "Prefix", "Tail", "Window", "KowitzZhao", "Residual", "Sharp", "Uniform"]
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
