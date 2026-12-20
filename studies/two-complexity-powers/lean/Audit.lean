import Expression
import Certificates
import Weight
import Packing
import Cubic
import Blocks
import Compress
import Stability
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Zhang
#print Twos.Build
#print Twos.cost
#print Twos.bits
#print Twos.rho
#print Twos.Core
#print Twos.cutoff
#print Twos.Pack
#print Twos.fits
#print Twos.envelope
#print Twos.saving
#print Twos.Small
#print Twos.conjecture_two
#check Twos.Build.lower
#check Twos.Build.upper
#check Twos.Build.optimal
#check Twos.Build.cubic
#check Twos.bits_tail
#check Twos.sum_bound
#check Twos.compress
#check Twos.stable
#check Twos.stable_odds
#check Twos.stable_cutoff
#check Twos.three16
#check Twos.five10
#check Twos.mixed81
#check Twos.mixed26
#check Twos.six16
#check Twos.ten10
#check Twos.product81
#check Twos.product26
#check Twos.packing_test
#check Twos.within_one
#check Twos.best
#check Twos.mixed_best
#check Twos.six_bound
#check Twos.ten_bound
#check Twos.six_strict
#check Twos.ten_strict
#check Twos.both_false
#check Twos.refutation
#print axioms Twos.Build.lower
#print axioms Twos.Build.upper
#print axioms Twos.by_twos
#print axioms Twos.even_build
#print axioms Twos.Build.cost_le
#print axioms Twos.Build.optimal
#print axioms Twos.Build.scale
#print axioms Twos.shifted
#print axioms Twos.two_pow
#print axioms Twos.pow_optimal
#print axioms Twos.bits_zero
#print axioms Twos.bits_step
#print axioms Twos.bits_even
#print axioms Twos.bits_odd
#print axioms Twos.bits_two
#print axioms Twos.bits_pos
#print axioms Twos.bits_succ
#print axioms Twos.bits_add
#print axioms Twos.bits_mul
#print axioms Twos.bits_div
#print axioms Twos.bits_ones
#print axioms Twos.bits_tail
#print axioms Twos.weight_sum
#print axioms Twos.Build.cubic
#print axioms Twos.rho_mul
#print axioms Twos.weight_le_rho
#print axioms Twos.sum_bound
#print axioms Twos.twos_count
#print axioms Twos.split_unique
#print axioms Twos.nonpower
#print axioms Twos.Build.gap
#print axioms Twos.rho_two
#print axioms Twos.core_scale
#print axioms Twos.core_mul
#print axioms Twos.core_sum
#print axioms Twos.compress
#print axioms Twos.rho_bound
#print axioms Twos.Build.extend
#print axioms Twos.reduce
#print axioms Twos.stable_step
#print axioms Twos.stable
#print axioms Twos.stable_odds
#print axioms Twos.stable_cutoff
#print axioms Twos.three16
#print axioms Twos.five10
#print axioms Twos.mixed81
#print axioms Twos.mixed26
#print axioms Twos.six
#print axioms Twos.ten
#print axioms Twos.six16
#print axioms Twos.ten10
#print axioms Twos.product81
#print axioms Twos.product26
#print axioms Twos.packing_test
#print axioms Twos.Pack.upper
#print axioms Twos.within_one
#print axioms Twos.best
#print axioms Twos.Small.mul
#print axioms Twos.Build.power
#print axioms Twos.Small.valid
#print axioms Twos.pack_build
#print axioms Twos.mixed
#print axioms Twos.mixed_best
#print axioms Twos.six_bound
#print axioms Twos.ten_bound
#print axioms Twos.six_strict
#print axioms Twos.ten_strict
#print axioms Twos.both_false
#print axioms Twos.refutation

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Expression", "Certificates", "Weight", "Packing", "Cubic", "Blocks", "Compress", "Stability", "Zhang"]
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
