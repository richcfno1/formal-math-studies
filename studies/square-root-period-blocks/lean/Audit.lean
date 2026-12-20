import Continuant
import Powers
import Quotients
import Arithmetic
import Progression
import SquareRoot
import Uniqueness
import Templates
import Strings
import Offsets
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Bare
#print Center.M
#print Center.symbol
#print Center.mul
#print Center.mat
#print Center.balance
#print Center.copies
#print Center.wing
#print Center.inner
#print Center.period
#print Center.nextQ
#print Center.digit
#print Center.path
#print Center.occurs
#print Center.showsBlock
#print Center.exactBlock
#print Center.initial
#print Center.delta
#print Center.radicand
#print Center.family
#print Center.conjecture
#print Center.middle
#print Center.shifted
#check Center.period_length
#check Center.repeat_iff
#check Center.balanced_iff
#check Center.parameters
#check Center.digits_injective
#check Center.loop_iff
#check Center.shows_iff
#check Center.non_square
#check Center.expansion_iff
#check Center.classify
#check Center.exact_of_absent
#check Center.family_iff
#check Center.singleton
#check Center.pair
#check Center.mixed_family
#check Center.refutation
#check Center.small_case
#check Center.offset_condition
#check Center.center_a
#check Center.bare_impossible
#print axioms Center.mul_assocM
#print axioms Center.mul_unit
#print axioms Center.unit_mul
#print axioms Center.mat_append
#print axioms Center.tr_mul
#print axioms Center.mat_reverse
#print axioms Center.unimodular
#print axioms Center.app_good
#print axioms Center.bounds
#print axioms Center.rev_good
#print axioms Center.bound_q
#print axioms Center.nonempty_cols
#print axioms Center.copies_step
#print axioms Center.copies_good
#print axioms Center.copies_length
#print axioms Center.reduce_power
#print axioms Center.positive_factor
#print axioms Center.repeat_iff
#print axioms Center.period_length
#print axioms Center.wing_good
#print axioms Center.inner_good
#print axioms Center.wing_mat
#print axioms Center.wing_condition
#print axioms Center.wing_valid
#print axioms Center.mixed
#print axioms Center.mat_inner
#print axioms Center.symmetric
#print axioms Center.obstruction
#print axioms Center.forced
#print axioms Center.balanced_iff
#print axioms Center.constructed
#print axioms Center.between
#print axioms Center.inverse_identity
#print axioms Center.parameters
#print axioms Center.characterization
#print axioms Center.join
#print axioms Center.path_value
#print axioms Center.path_digit
#print axioms Center.forever
#print axioms Center.primitive
#print axioms Center.expansion
#print axioms Center.recovered
#print axioms Center.linear
#print axioms Center.quadratic
#print axioms Center.cycle_any
#print axioms Center.cycle
#print axioms Center.occurs_iff
#print axioms Center.move
#print axioms Center.live_step
#print axioms Center.live_ge
#print axioms Center.live_ne
#print axioms Center.inv_step
#print axioms Center.stretch
#print axioms Center.growth
#print axioms Center.double_growth
#print axioms Center.bounded_gap
#print axioms Center.digits_injective
#print axioms Center.loop_iff
#print axioms Center.digits_path
#print axioms Center.shows_iff
#print axioms Center.exact_of_absent
#print axioms Center.non_square
#print axioms Center.expansion_iff
#print axioms Center.copies_ne
#print axioms Center.classify
#print axioms Center.limit_word
#print axioms Center.absent
#print axioms Center.make
#print axioms Center.family_iff
#print axioms Center.singleton
#print axioms Center.pair
#print axioms Center.mixed_family
#print axioms Center.refutation
#print axioms Center.small_case
#print axioms Center.middle_mat
#print axioms Center.middle_symmetric
#print axioms Center.offset_residual
#print axioms Center.offset_condition
#print axioms Center.center_a
#print axioms Center.bare_impossible

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Continuant", "Powers", "Quotients", "Arithmetic", "Progression", "SquareRoot", "Uniqueness", "Templates", "Strings", "Offsets", "Bare"]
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
