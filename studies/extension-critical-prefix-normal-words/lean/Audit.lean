import Word
import Average
import Swap
import Harris
import Monotone
import Exchange
import Pivot
import Product
import Moment
import Short
import Bias
import Long
import Contrast
import Failures
import Density
import Scale
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Limit
#print PN.Word
#print PN.digit
#print PN.seg
#print PN.ones
#print PN.Normal
#print PN.appendOne
#print PN.Critical
#print PN.pnw
#print PN.ecrit
#print PN.scale
#print PN.avg
#print PN.flag
#print PN.prob
#print PN.tail
#print PN.High
#print PN.Short
#print PN.Long
#print PN.flip
#print PN.piv
#print PN.sign
#print PN.S
#print PN.W
#print PN.Z
#print PN.bias
#check PN.separated
#check PN.witness
#check PN.independent
#check PN.harris
#check PN.normal_down
#check PN.exchange_prob
#check PN.low_prob
#check PN.short_est
#check PN.pivot_mean
#check PN.long_point
#check PN.moment
#check PN.long_est
#check PN.bias_square
#check PN.weighted_bound
#check PN.fault_est
#check PN.failure_est
#check PN.density
#check PN.numeric
#check PN.pnw_pos
#check PN.scale_bounds
#check PN.quantitative
#check PN.power_bound
#check PN.eighth_power
#check PN.limit_zero
#print axioms PN.mem_seg
#print axioms PN.seg_card
#print axioms PN.ones_le
#print axioms PN.split
#print axioms PN.separated
#print axioms PN.same_seg
#print axioms PN.tail_one
#print axioms PN.witness
#print axioms PN.flag_true
#print axioms PN.flag_false
#print axioms PN.flag_nonneg
#print axioms PN.flag_le
#print axioms PN.flag_and
#print axioms PN.avg_le
#print axioms PN.avg_nonneg
#print axioms PN.avg_eq
#print axioms PN.avg_const
#print axioms PN.avg_add
#print axioms PN.avg_mul
#print axioms PN.avg_right
#print axioms PN.avg_sum
#print axioms PN.avg_product
#print axioms PN.prob_count
#print axioms PN.prob_le
#print axioms PN.prob_nonneg
#print axioms PN.prob_univ
#print axioms PN.union_bound
#print axioms PN.swapped
#print axioms PN.avg_swap
#print axioms PN.factor_avg
#print axioms PN.independent
#print axioms PN.corr_empty
#print axioms PN.corr_full
#print axioms PN.flag_mono
#print axioms PN.resample
#print axioms PN.corr_double
#print axioms PN.harris
#print axioms PN.ones_congr
#print axioms PN.step_ones
#print axioms PN.step_strict
#print axioms PN.first_fixed
#print axioms PN.normal_down
#print axioms PN.high_dep
#print axioms PN.high_up
#print axioms PN.short_harris
#print axioms PN.avg_inv
#print axioms PN.flip_inv
#print axioms PN.bit_half
#print axioms PN.exchange_inv
#print axioms PN.exchange_words
#print axioms PN.exchange_ones
#print axioms PN.exchange_prob
#print axioms PN.prob_not
#print axioms PN.one_digit
#print axioms PN.one_more
#print axioms PN.low_dep
#print axioms PN.low_prob
#print axioms PN.small_low
#print axioms PN.small_est
#print axioms PN.short_est
#print axioms PN.piv_nonneg
#print axioms PN.flip_step
#print axioms PN.flip_norm
#print axioms PN.pivot_id
#print axioms PN.pivot_mean
#print axioms PN.pivotal
#print axioms PN.long_point
#print axioms PN.W_nonneg
#print axioms PN.W_sum
#print axioms PN.W_square
#print axioms PN.pair_moment
#print axioms PN.moment
#print axioms PN.simple_moment
#print axioms PN.subset_sum
#print axioms PN.long_est
#print axioms PN.tame
#print axioms PN.harmonic_est
#print axioms PN.bias_square
#print axioms PN.heavy
#print axioms PN.front
#print axioms PN.rear
#print axioms PN.contrast_bound
#print axioms PN.contrast_sum
#print axioms PN.contrast_square
#print axioms PN.contrast_sign
#print axioms PN.signed_ones
#print axioms PN.weighted_bound
#print axioms PN.heavy_zero
#print axioms PN.fault_est
#print axioms PN.failure_est
#print axioms PN.few_bad
#print axioms PN.small_energy
#print axioms PN.tilted_density
#print axioms PN.density
#print axioms PN.critical_split
#print axioms PN.scale_real
#print axioms PN.scale_nat
#print axioms PN.numeric
#print axioms PN.pnw_pos
#print axioms PN.scale_bounds
#print axioms PN.scale_tendsto
#print axioms PN.exp_cover
#print axioms PN.quantitative
#print axioms PN.power_bound
#print axioms PN.eighth_power
#print axioms PN.limit_zero

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Word", "Average", "Swap", "Harris", "Monotone", "Exchange", "Pivot", "Product", "Moment", "Short", "Bias", "Long", "Contrast", "Failures", "Density", "Scale", "Limit"]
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
