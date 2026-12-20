import Hyper
import Decode
import Distinct
import Floor
import Box
import Weight
import Normalizer
import Squares
import Pairs
import Todd
import Prime
import Collision
import Denominators
import Sixdeniers
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Ranges
#print ExtendedBell.Params
#print ExtendedBell.Q
#print ExtendedBell.den
#print ExtendedBell.hyper
#print ExtendedBell.bellSeries
#print ExtendedBell.B
#print ExtendedBell.ker
#print ExtendedBell.IntegerAt
#print ExtendedBell.Whole
#print ExtendedBell.Factorial
#print ExtendedBell.box
#print ExtendedBell.missing
#print ExtendedBell.universal
#print ExtendedBell.corrected
#print ExtendedBell.Adaptable
#print ExtendedBell.pair
#print ExtendedBell.todd
#print ExtendedBell.rep
#print ExtendedBell.Natural
#print ExtendedBell.blocks
#print ExtendedBell.preserved
#check ExtendedBell.integer_iff
#check ExtendedBell.differential
#check ExtendedBell.recursion
#check ExtendedBell.initial
#check ExtendedBell.first
#check ExtendedBell.B_pos
#check ExtendedBell.second_formula
#check ExtendedBell.determines
#check ExtendedBell.curve_inj
#check ExtendedBell.distinct
#check ExtendedBell.count_super
#check ExtendedBell.boxed
#check ExtendedBell.weighted
#check ExtendedBell.integral
#check ExtendedBell.repeated
#check ExtendedBell.block
#check ExtendedBell.cleared
#check ExtendedBell.uniform
#check ExtendedBell.corrected_integral
#check ExtendedBell.corrected_distinct
#check ExtendedBell.adaptation
#check ExtendedBell.obstruction
#check ExtendedBell.repeated_iff
#check ExtendedBell.two
#check ExtendedBell.refuted
#check ExtendedBell.pair_iff
#check ExtendedBell.exceptional
#check ExtendedBell.A061683
#check ExtendedBell.minimal_second
#check ExtendedBell.early
#check ExtendedBell.first_touch
#check ExtendedBell.denominator_prime
#check ExtendedBell.multiplier_necessary
#check ExtendedBell.no_rescaling
#check ExtendedBell.unchanged
#check ExtendedBell.preserved_integral
#check ExtendedBell.preserved_distinct
#print ExtendedBell.Begins
#check ExtendedBell.B_grows
#check ExtendedBell.corrected_grows
#check ExtendedBell.distinct_range
#check ExtendedBell.corrected_range
#check ExtendedBell.preserved_range
#check ExtendedBell.adaptation_range
#print axioms ExtendedBell.Q_cons
#print axioms ExtendedBell.Q_empty
#print axioms ExtendedBell.Q_add
#print axioms ExtendedBell.Q_zero
#print axioms ExtendedBell.Q_pos
#print axioms ExtendedBell.den_pos
#print axioms ExtendedBell.start
#print axioms ExtendedBell.initial
#print axioms ExtendedBell.differential
#print axioms ExtendedBell.coeff_rule
#print axioms ExtendedBell.ker_pos
#print axioms ExtendedBell.term
#print axioms ExtendedBell.recursion
#print axioms ExtendedBell.ker_zero
#print axioms ExtendedBell.ker_symm
#print axioms ExtendedBell.first
#print axioms ExtendedBell.second
#print axioms ExtendedBell.third
#print axioms ExtendedBell.B_pos
#print axioms ExtendedBell.V_pos
#print axioms ExtendedBell.kernel
#print axioms ExtendedBell.triangular
#print axioms ExtendedBell.part_sum
#print axioms ExtendedBell.determines
#print axioms ExtendedBell.curve_cons
#print axioms ExtendedBell.at_nat
#print axioms ExtendedBell.at_V
#print axioms ExtendedBell.curve_eq
#print axioms ExtendedBell.root_test
#print axioms ExtendedBell.root_iff
#print axioms ExtendedBell.linear_ne
#print axioms ExtendedBell.curve_inj
#print axioms ExtendedBell.distinct
#print axioms ExtendedBell.floor_inc
#print axioms ExtendedBell.shift_right
#print axioms ExtendedBell.count_full
#print axioms ExtendedBell.shift_left
#print axioms ExtendedBell.count_lt
#print axioms ExtendedBell.count_small
#print axioms ExtendedBell.count_super
#print axioms ExtendedBell.box_pos
#print axioms ExtendedBell.box_succ
#print axioms ExtendedBell.box_prod
#print axioms ExtendedBell.box_symm
#print axioms ExtendedBell.box_zero
#print axioms ExtendedBell.box_one
#print axioms ExtendedBell.prime_layers
#print axioms ExtendedBell.v_asc
#print axioms ExtendedBell.layers
#print axioms ExtendedBell.boxed
#print axioms ExtendedBell.boxed_left
#print axioms ExtendedBell.IntegerAt.nat
#print axioms ExtendedBell.IntegerAt.mul
#print axioms ExtendedBell.IntegerAt.add
#print axioms ExtendedBell.IntegerAt.sum
#print axioms ExtendedBell.Factorial.combine
#print axioms ExtendedBell.Factorial.box
#print axioms ExtendedBell.adjusted
#print axioms ExtendedBell.weighted
#print axioms ExtendedBell.integral
#print axioms ExtendedBell.block
#print axioms ExtendedBell.repeated
#print axioms ExtendedBell.missing_cons
#print axioms ExtendedBell.completed
#print axioms ExtendedBell.cleared
#print axioms ExtendedBell.divides_box
#print axioms ExtendedBell.uniform
#print axioms ExtendedBell.corrected_integral
#print axioms ExtendedBell.corrected_first
#print axioms ExtendedBell.corrected_distinct
#print axioms ExtendedBell.adaptation
#print axioms ExtendedBell.one_cons
#print axioms ExtendedBell.rise_cons
#print axioms ExtendedBell.rise_eq
#print axioms ExtendedBell.second_formula
#print axioms ExtendedBell.second_obstruction
#print axioms ExtendedBell.necessary
#print axioms ExtendedBell.obstruction
#print axioms ExtendedBell.repeated_one
#print axioms ExtendedBell.repeated_iff
#print axioms ExtendedBell.arithmetic
#print axioms ExtendedBell.exceptional
#print axioms ExtendedBell.nonintegral
#print axioms ExtendedBell.sorted_iff
#print axioms ExtendedBell.pair_iff
#print axioms ExtendedBell.todd_pos
#print axioms ExtendedBell.todd_at
#print axioms ExtendedBell.cost_bound
#print axioms ExtendedBell.single_cost
#print axioms ExtendedBell.total_cost
#print axioms ExtendedBell.first_divides
#print axioms ExtendedBell.minimal_second
#print axioms ExtendedBell.val_first
#print axioms ExtendedBell.val_once
#print axioms ExtendedBell.val_choose
#print axioms ExtendedBell.Q_pow
#print axioms ExtendedBell.val_weight
#print axioms ExtendedBell.entry_pos
#print axioms ExtendedBell.rep_sum
#print axioms ExtendedBell.val_entry
#print axioms ExtendedBell.val_sum
#print axioms ExtendedBell.minimum
#print axioms ExtendedBell.early_factor
#print axioms ExtendedBell.early
#print axioms ExtendedBell.first_touch
#print axioms ExtendedBell.middle
#print axioms ExtendedBell.off_center
#print axioms ExtendedBell.denominator_prime
#print axioms ExtendedBell.multiplier_necessary
#print axioms ExtendedBell.no_rescaling
#print axioms ExtendedBell.integer_iff
#print axioms ExtendedBell.two
#print axioms ExtendedBell.refuted
#print axioms ExtendedBell.blocks.interval
#print axioms ExtendedBell.blocks.add
#print axioms ExtendedBell.blocks.ones
#print axioms ExtendedBell.blocks.A061683
#print axioms ExtendedBell.blocks.factorial
#print axioms ExtendedBell.A061683
#print axioms ExtendedBell.unchanged
#print axioms ExtendedBell.preserved_integral
#print axioms ExtendedBell.identified
#print axioms ExtendedBell.preserved_distinct
#print axioms ExtendedBell.Q_step
#print axioms ExtendedBell.B_grows
#print axioms ExtendedBell.corrected_grows
#print axioms ExtendedBell.corrected_zero
#print axioms ExtendedBell.tail_unique
#print axioms ExtendedBell.Begins.tail
#print axioms ExtendedBell.Begins.eq
#print axioms ExtendedBell.begins_two
#print axioms ExtendedBell.B_begins
#print axioms ExtendedBell.corrected_two
#print axioms ExtendedBell.corrected_one
#print axioms ExtendedBell.distinct_range
#print axioms ExtendedBell.corrected_one_even
#print axioms ExtendedBell.corrected_two_even
#print axioms ExtendedBell.blocks_separated
#print axioms ExtendedBell.preserved_range
#print axioms ExtendedBell.zero_weight_second
#print axioms ExtendedBell.factorial_match
#print axioms ExtendedBell.corrected_separated
#print axioms ExtendedBell.corrected_range
#print axioms ExtendedBell.adaptation_range

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Hyper", "Decode", "Distinct", "Floor", "Box", "Weight", "Normalizer", "Squares", "Pairs", "Todd", "Prime", "Collision", "Denominators", "Sixdeniers", "Ranges"]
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
