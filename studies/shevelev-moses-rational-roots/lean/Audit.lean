import Basis
import Identities
import Jet
import Expansion
import Reduction
import Lifting
import Two
import Odd
import Leading
import Arithmetic
import Radical
import Journal
import Center
import Clear
import Plus
import Minus
import RationalZero
import RootTheorem
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Simple
open Shevelev

#print Shevelev.Source
#print Shevelev.shift
#print Shevelev.ell
#print Shevelev.D
#print Shevelev.B
#print Shevelev.S
#print Shevelev.E
#print Shevelev.O
#print Shevelev.Step
#print Shevelev.Aff
#print Shevelev.F
#print Shevelev.mass
#print Shevelev.rad
#print Shevelev.P
#print Shevelev.conjectureOne
#print Shevelev.T
#print Shevelev.U
#print Shevelev.J
#print Shevelev.G
#print Shevelev.RationalZeros
#print Shevelev.conjectureFour
#check Shevelev.fold_odd
#check Shevelev.Step.expansion
#check Shevelev.lift_two
#check Shevelev.lift_odd
#check Shevelev.base_odd
#check Shevelev.nine
#check Shevelev.full_two
#check Shevelev.full_odd
#check Shevelev.odd_mass
#check Shevelev.exponent
#check Shevelev.formula
#check Shevelev.even_rule
#check Shevelev.odd_rule
#check Shevelev.sourceP
#check Shevelev.determine
#check Shevelev.conjecture
#check Shevelev.all_coefficients
#check Shevelev.baseChange
#check Shevelev.rational
#check Shevelev.massJ
#check Shevelev.nextT
#check Shevelev.second
#check Shevelev.last_two
#check Shevelev.den_lift
#check Shevelev.odd_den
#check Shevelev.positive
#check Shevelev.factor
#check Shevelev.low
#check Shevelev.high
#check Shevelev.third
#check Shevelev.T_roots
#check Shevelev.S_roots
#check Shevelev.eval_P
#check Shevelev.classification
#check Shevelev.fourth
#check Shevelev.slope_step
#check Shevelev.growth
#check Shevelev.sum_slope
#check Shevelev.identify
#check Shevelev.simple
#check Shevelev.slope
#print axioms Shevelev.D_add
#print axioms Shevelev.B_add
#print axioms Shevelev.S_add
#print axioms Shevelev.B_rev
#print axioms Shevelev.D_rev
#print axioms Shevelev.S_rev
#print axioms Shevelev.fold_odd
#print axioms Shevelev.map_D
#print axioms Shevelev.map_S
#print axioms Shevelev.Aff.plus
#print axioms Shevelev.Aff.times
#print axioms Shevelev.affine
#print axioms Shevelev.steps
#print axioms Shevelev.choose2
#print axioms Shevelev.Step.diag
#print axioms Shevelev.Step.expansion
#print axioms Shevelev.mass_iff
#print axioms Shevelev.mass_poly
#print axioms Shevelev.mass_zero
#print axioms Shevelev.redX
#print axioms Shevelev.test
#print axioms Shevelev.pc
#print axioms Shevelev.translate
#print axioms Shevelev.monoD
#print axioms Shevelev.monoB
#print axioms Shevelev.cancel_mass
#print axioms Shevelev.mult_mass
#print axioms Shevelev.expand_test
#print axioms Shevelev.repeats
#print axioms Shevelev.transfer
#print axioms Shevelev.lift_odd
#print axioms Shevelev.unchanged
#print axioms Shevelev.two_g
#print axioms Shevelev.lift_two
#print axioms Shevelev.pow_two
#print axioms Shevelev.base_odd
#print axioms Shevelev.nine
#print axioms Shevelev.lower_pow
#print axioms Shevelev.upper_pow
#print axioms Shevelev.Top.linear
#print axioms Shevelev.topD
#print axioms Shevelev.topF
#print axioms Shevelev.topO
#print axioms Shevelev.capF
#print axioms Shevelev.extend_mass
#print axioms Shevelev.full_odd
#print axioms Shevelev.full_two
#print axioms Shevelev.even_mass
#print axioms Shevelev.capO
#print axioms Shevelev.odd_mass
#print axioms Shevelev.even_eq
#print axioms Shevelev.odd_eq
#print axioms Shevelev.exponent
#print axioms Shevelev.rest
#print axioms Shevelev.quotient
#print axioms Shevelev.by_powers
#print axioms Shevelev.formula
#print axioms Shevelev.stepE
#print axioms Shevelev.stepB
#print axioms Shevelev.moveE
#print axioms Shevelev.stepO
#print axioms Shevelev.even_rule
#print axioms Shevelev.transition
#print axioms Shevelev.odd_rule
#print axioms Shevelev.ell_eq
#print axioms Shevelev.shift_even
#print axioms Shevelev.shift_odd
#print axioms Shevelev.sourceP
#print axioms Shevelev.determine
#print axioms Shevelev.unique
#print axioms Shevelev.conjecture
#print axioms Shevelev.all_coefficients
#print axioms Shevelev.baseChange
#print axioms Shevelev.rational
#print axioms Shevelev.center
#print axioms Shevelev.twice
#print axioms Shevelev.startT
#print axioms Shevelev.nextT
#print axioms Shevelev.topJ
#print axioms Shevelev.massJ
#print axioms Shevelev.nextD
#print axioms Shevelev.second
#print axioms Shevelev.scaled
#print axioms Shevelev.last_two
#print axioms Shevelev.cancel_num
#print axioms Shevelev.den_lift
#print axioms Shevelev.odd_den
#print axioms Shevelev.dpos
#print axioms Shevelev.grow
#print axioms Shevelev.positive
#print axioms Shevelev.T_zero
#print axioms Shevelev.D_zero
#print axioms Shevelev.S_zero
#print axioms Shevelev.factor
#print axioms Shevelev.d_nonzero
#print axioms Shevelev.low
#print axioms Shevelev.pairU
#print axioms Shevelev.high
#print axioms Shevelev.odd_third
#print axioms Shevelev.third
#print axioms Shevelev.small
#print axioms Shevelev.T_roots
#print axioms Shevelev.S_roots
#print axioms Shevelev.eval_P
#print axioms Shevelev.classification
#print axioms Shevelev.fourth
#print axioms Shevelev.nextG
#print axioms Shevelev.zeros
#print axioms Shevelev.slope_step
#print axioms Shevelev.growth
#print axioms Shevelev.sum_slope
#print axioms Shevelev.identify
#print axioms Shevelev.simple
#print axioms Shevelev.slope

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Identities", "Jet", "Expansion", "Reduction", "Lifting", "Two", "Odd", "Leading", "Arithmetic", "Radical", "Journal", "Center", "Clear", "Plus", "Minus", "RationalZero", "RootTheorem", "Simple"]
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
