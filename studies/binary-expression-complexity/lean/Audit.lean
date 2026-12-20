import Leaves
import Slack
import Trace
import Reduction
import Coding
import Sparsity
import Blocks
import Ratio
import Density
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Campbell
#print Campbell.Form
#print Campbell.cost
#print Campbell.Safe
#print Campbell.degree
#print Campbell.Budget
#print Campbell.Trace
#print Campbell.Trace.value
#print Campbell.Trace.nodes
#print Campbell.Trace.mass
#print Campbell.Reduced
#print Campbell.code
#print Campbell.Short
#print Campbell.exceptions
#print Campbell.ratio
#print Campbell.factor
#print Campbell.lowRatio
#print Campbell.conjecture_one
#print Campbell.predicted
#check Campbell.optimal
#check Campbell.Form.cost_le
#check Campbell.Form.upper
#check Campbell.cost_pow
#check Campbell.safe_general
#check Campbell.safe_two
#check Campbell.reduction
#check Campbell.description
#check Campbell.code_prefix
#check Campbell.code_length
#check Campbell.code_count
#check Campbell.sparse
#check Campbell.exception_bound
#check Campbell.power_saving
#check Campbell.easy_count
#check Campbell.hard_exists
#check Campbell.defeats
#check Campbell.large_ratio
#check Campbell.no_asymptotic
#check Campbell.density_zero
#check Campbell.alphabet_gap
#check Campbell.against
#check Campbell.refutation
#check Campbell.few_predicted
#check Campbell.binary_exception
#check Campbell.binary_density
#check Campbell.binary_no_limit
#print axioms Campbell.Form.pos
#print axioms Campbell.all_ones
#print axioms Campbell.optimal
#print axioms Campbell.Form.cost_le
#print axioms Campbell.Form.upper
#print axioms Campbell.powers
#print axioms Campbell.cost_pow
#print axioms Campbell.expansion
#print axioms Campbell.loss_succ
#print axioms Campbell.safe_general
#print axioms Campbell.safe_two
#print axioms Campbell.Budget.mul
#print axioms Campbell.Budget.weaken
#print axioms Campbell.Budget.bump
#print axioms Campbell.Budget.base
#print axioms Campbell.Budget.leaf
#print axioms Campbell.rank_bound
#print axioms Campbell.Trace.shift_eval
#print axioms Campbell.Trace.shift_mass
#print axioms Campbell.Trace.shift_nodes
#print axioms Campbell.Reduced.weaken
#print axioms Campbell.Reduced.leaf
#print axioms Campbell.Reduced.describe
#print axioms Campbell.Reduced.power
#print axioms Campbell.Reduced.product
#print axioms Campbell.Reduced.sum_many
#print axioms Campbell.Reduced.sum_one
#print axioms Campbell.Reduced.sum
#print axioms Campbell.reduction
#print axioms Campbell.description
#print axioms Campbell.high_ne
#print axioms Campbell.unary_prefix
#print axioms Campbell.offset_prefix
#print axioms Campbell.flag_inj
#print axioms Campbell.code_prefix
#print axioms Campbell.code_length
#print axioms Campbell.pad_inj
#print axioms Campbell.code_count
#print axioms Campbell.short_code
#print axioms Campbell.sparse
#print axioms Campbell.exception_bound
#print axioms Campbell.power_saving
#print axioms Campbell.density_bound
#print axioms Campbell.log_block
#print axioms Campbell.easy_count
#print axioms Campbell.hard_exists
#print axioms Campbell.not_short
#print axioms Campbell.defeats
#print axioms Campbell.factor_gt
#print axioms Campbell.integer_gap
#print axioms Campbell.ratio_gt
#print axioms Campbell.large_ratio
#print axioms Campbell.no_asymptotic
#print axioms Campbell.low_count
#print axioms Campbell.low_density_bound
#print axioms Campbell.density_zero
#print axioms Campbell.alphabet_gap
#print axioms Campbell.against
#print axioms Campbell.refutation
#print axioms Campbell.few_predicted
#print axioms Campbell.binary_exception
#print axioms Campbell.binary_density
#print axioms Campbell.binary_no_limit

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Leaves", "Slack", "Trace", "Reduction", "Coding", "Sparsity", "Blocks", "Ratio", "Density", "Campbell"]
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
