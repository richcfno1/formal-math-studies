import Equation
import Indices
import Rigid
import Affine
import Discrepancy
import Kernel
import Recurrence
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import KM
#print Complementary.Pair
#print Complementary.Indices
#print Complementary.A
#print Complementary.B
#print Complementary.bit
#print Complementary.Gaps
#print Complementary.Recurrent
#print Complementary.traceAt
#print Complementary.kernel
#print Complementary.count
#print Complementary.error
#print Complementary.indicator
#check Complementary.nonempty
#check Complementary.Pair.unique
#check Complementary.unique_indices
#check Complementary.mark
#check Complementary.gap_set
#check Complementary.affine_rigidity
#check Complementary.no_tail_period
#check Complementary.recurrent_bounded
#check Complementary.conjecture8_indices
#check Complementary.printed_gaps
#check Complementary.printed_false
#check Complementary.all_bases
#check Complementary.discrepancy
#check Complementary.arithmetic
#print axioms Complementary.zero
#print axioms Complementary.one
#print axioms Complementary.two
#print axioms Complementary.digit
#print axioms Complementary.inv_digit
#print axioms Complementary.A_mono
#print axioms Complementary.B_mono
#print axioms Complementary.avoid
#print axioms Complementary.cover
#print axioms Complementary.equation
#print axioms Complementary.solution
#print axioms Complementary.Pair.le_at
#print axioms Complementary.Pair.unique
#print axioms Complementary.mark
#print axioms Complementary.hits
#print axioms Complementary.bounded_wait
#print axioms Complementary.next_hit
#print axioms Complementary.R_mono
#print axioms Complementary.R_bit
#print axioms Complementary.enumeration
#print axioms Complementary.marks
#print axioms Complementary.gap_le
#print axioms Complementary.realized
#print axioms Complementary.approx_eq
#print axioms Complementary.gap_set
#print axioms Complementary.hit_mod
#print axioms Complementary.zero_mod
#print axioms Complementary.sample
#print axioms Complementary.same_residue
#print axioms Complementary.next_one
#print axioms Complementary.next_two
#print axioms Complementary.lift_digit
#print axioms Complementary.congruences
#print axioms Complementary.rigid
#print axioms Complementary.digit_select
#print axioms Complementary.affine_rigidity
#print axioms Complementary.no_tail_period
#print axioms Complementary.product_unit
#print axioms Complementary.jump_exists
#print axioms Complementary.kernel_step
#print axioms Complementary.kernel_double
#print axioms Complementary.unit_power
#print axioms Complementary.kernel_infinite
#print axioms Complementary.gap_rec
#print axioms Complementary.finite_repeat
#print axioms Complementary.recurrent_bounded
#print axioms Complementary.affine_tail
#print axioms Complementary.period_of_shift
#print axioms Complementary.not_recurrent
#print axioms Complementary.count_three
#print axioms Complementary.perm_three
#print axioms Complementary.decimate
#print axioms Complementary.remainder
#print axioms Complementary.discrepancy
#print axioms Complementary.uniform_power
#print axioms Complementary.nonempty
#print axioms Complementary.unique_indices
#print axioms Complementary.conjecture8_indices
#print axioms Complementary.printed_gaps
#print axioms Complementary.printed_false
#print axioms Complementary.indicator_eq
#print axioms Complementary.all_bases
#print axioms Complementary.arithmetic

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Equation", "Indices", "Rigid", "Affine", "Discrepancy", "Kernel", "Recurrence", "KM"]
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
