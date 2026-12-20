import Coins
import Windows
import Irrational
import Rational
import Threshold
import Limit
import Endpoints
import Translate
import Period
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Shallit
#print Beatty.coin
#print Beatty.InTail
#print Beatty.Can
#print Beatty.Gap
#print Beatty.G
#print Beatty.Sparse
#print Beatty.defect
#print Beatty.Upper
#print Beatty.Lower
#print Beatty.Small
#print Beatty.Rule
#print Beatty.lastGap
#print Beatty.Slope
#print Beatty.Sublinear
#print Beatty.Shift
#print Beatty.rationalOrder
#print Beatty.Law
#check Beatty.tail_iff
#check Beatty.spend
#check Beatty.sparse_upper
#check Beatty.obstacle
#check Beatty.windows
#check Beatty.irrational_windows
#check Beatty.rational_windows
#check Beatty.sharp_order
#check Beatty.compression
#check Beatty.missing
#check Beatty.rule_bounds
#check Beatty.bounds
#check Beatty.rule_limit
#check Beatty.ordinary_limit
#check Beatty.spaced_limit
#check Beatty.bounded_jumps
#check Beatty.tiny_gap
#check Beatty.tiny_limit
#check Beatty.integer_unbounded
#check Beatty.affine_period
#check Beatty.irrational_law
#check Beatty.shallit
#check Beatty.rational_law
#check Beatty.nonintegral_law
#check Beatty.all_slopes
#print axioms Beatty.defect.add
#print axioms Beatty.defect.sub
#print axioms Beatty.defect.scale
#print axioms Beatty.defect.le
#print axioms Beatty.residue
#print axioms Beatty.coin_bounds
#print axioms Beatty.coin_ge
#print axioms Beatty.InTail.lower
#print axioms Beatty.InTail.res
#print axioms Beatty.tail_iff
#print axioms Beatty.sum_lower
#print axioms Beatty.Sparse.can
#print axioms Beatty.spend
#print axioms Beatty.sparse_upper
#print axioms Beatty.sum_defect
#print axioms Beatty.obstacle
#print axioms Beatty.small_step
#print axioms Beatty.windows
#print axioms Beatty.irrational_upper
#print axioms Beatty.irrational_lower
#print axioms Beatty.irrational_windows
#print axioms Beatty.rational_residue
#print axioms Beatty.rational_le
#print axioms Beatty.rational_find
#print axioms Beatty.rational_windows
#print axioms Beatty.sharp_order
#print axioms Beatty.compression
#print axioms Beatty.missing
#print axioms Beatty.max_gap
#print axioms Beatty.rule_bounds
#print axioms Beatty.ordinary
#print axioms Beatty.bounds
#print axioms Beatty.slope_of_bound
#print axioms Beatty.rule_limit
#print axioms Beatty.ordinary_limit
#print axioms Beatty.spaced_limit
#print axioms Beatty.bounded_jumps
#print axioms Beatty.tiny_cover
#print axioms Beatty.tiny_gap
#print axioms Beatty.tiny_limit
#print axioms Beatty.integer_divides
#print axioms Beatty.integer_unbounded
#print axioms Beatty.rational_shift
#print axioms Beatty.forward_tail
#print axioms Beatty.shift_up
#print axioms Beatty.shift_down
#print axioms Beatty.add_multiple
#print axioms Beatty.backward_tail
#print axioms Beatty.sub_multiple
#print axioms Beatty.lift
#print axioms Beatty.lower
#print axioms Beatty.affine_period
#print axioms Beatty.law_of_windows
#print axioms Beatty.irrational_law
#print axioms Beatty.shallit
#print axioms Beatty.rational_law
#print axioms Beatty.nonintegral_law
#print axioms Beatty.all_slopes

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Coins", "Windows", "Irrational", "Rational", "Threshold", "Limit", "Endpoints", "Translate", "Period", "Shallit"]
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
