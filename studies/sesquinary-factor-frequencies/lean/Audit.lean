import Digits
import Ancestors
import Mismatch
import Sums
import Contraction
import Windows
import Centers
import Approximation
import Uniform
import Means
import Recursion
import PairMeans
import Denominators
import Filtered
import Factors
import Mirror
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Conjectures
#print SQ.value
#print SQ.total
#print SQ.X
#print SQ.t
#print SQ.read
#print SQ.tail
#print SQ.count
#print SQ.density
#print SQ.freq
#print SQ.rate
#print SQ.Uniform
#print SQ.den
#print SQ.Fits
#check SQ.original
#check SQ.digits_correct
#check SQ.direct_count
#check SQ.all_coprime
#check SQ.arithmetic
#check SQ.denom_t
#check SQ.denom_x
#check SQ.pair_t
#check SQ.pair_x
#check SQ.conjecture7
#check SQ.conjecture8
#check SQ.conjecture9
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
#print axioms SQ.Agree.edge
#print axioms SQ.t_equal
#print axioms SQ.t_different
#print axioms SQ.interval_residue
#print axioms SQ.t_short
#print axioms SQ.back_mono
#print axioms SQ.back_shift
#print axioms SQ.t_shift
#print axioms SQ.profile_t
#print axioms SQ.profile_x
#print axioms SQ.Profile.gap_sum
#print axioms SQ.permute
#print axioms SQ.ratio_bound
#print axioms SQ.not_multiple
#print axioms SQ.many_hits
#print axioms SQ.many_cuts
#print axioms SQ.certified
#print axioms SQ.abs_sum
#print axioms SQ.tile
#print axioms SQ.extend
#print axioms SQ.adjacent
#print axioms SQ.f_abs
#print axioms SQ.sum_ancestral
#print axioms SQ.bound_one
#print axioms SQ.pair_abs
#print axioms SQ.vanish
#print axioms SQ.pair_sum
#print axioms SQ.thin
#print axioms SQ.contract
#print axioms SQ.power_bound
#print axioms SQ.shrink_bound
#print axioms SQ.cancellation
#print axioms SQ.Local.swap_local
#print axioms SQ.Local.avg_unit
#print axioms SQ.avg_swap
#print axioms SQ.Local.slope_bound
#print axioms SQ.read_value
#print axioms SQ.Profile.exact_row
#print axioms SQ.unit_gap
#print axioms SQ.Profile.row_bound
#print axioms SQ.center_swap
#print axioms SQ.Local.center_unit
#print axioms SQ.decompose
#print axioms SQ.Profile.column
#print axioms SQ.Profile.grid
#print axioms SQ.Profile.close
#print axioms SQ.system_t
#print axioms SQ.system_x
#print axioms SQ.large_grid
#print axioms SQ.System.approx
#print axioms SQ.Uniform.tendsto
#print axioms SQ.Close.rate_bound
#print axioms SQ.Approx.around
#print axioms SQ.Approx.cauchy
#print axioms SQ.Approx.uniform
#print axioms SQ.System.uniform_one
#print axioms SQ.System.limit
#print axioms SQ.residue_rates
#print axioms SQ.System.scaled_limit
#print axioms SQ.System.uniform
#print axioms SQ.System.sum_means
#print axioms SQ.step_coprime
#print axioms SQ.system_seq
#print axioms SQ.block_seq
#print axioms SQ.Local.reduce
#print axioms SQ.Local.pull_local
#print axioms SQ.pull_swap
#print axioms SQ.pull_rate
#print axioms SQ.phase_limit
#print axioms SQ.recurrence
#print axioms SQ.Local.weaken
#print axioms SQ.mean_one
#print axioms SQ.pull_inv
#print axioms SQ.mean_t2_eq
#print axioms SQ.mean_t2
#print axioms SQ.mean_x2
#print axioms SQ.den_pos
#print axioms SQ.Integral.pull_integral
#print axioms SQ.denom_two
#print axioms SQ.boundary_three
#print axioms SQ.denom_three
#print axioms SQ.denom_step
#print axioms SQ.denom_t
#print axioms SQ.denom_x
#print axioms SQ.filtered_step
#print axioms SQ.coprime_three
#print axioms SQ.Uniform.filtered_uniform
#print axioms SQ.denominated
#print axioms SQ.all_steps
#print axioms SQ.read_congr
#print axioms SQ.read_neg
#print axioms SQ.test_local
#print axioms SQ.test_integral
#print axioms SQ.twice
#print axioms SQ.test_swap
#print axioms SQ.density_rate
#print axioms SQ.direct_count
#print axioms SQ.all_coprime
#print axioms SQ.complement
#print axioms SQ.arithmetic
#print axioms SQ.Local.rev_local
#print axioms SQ.Local.width_local
#print axioms SQ.reflect_sum
#print axioms SQ.reflection
#print axioms SQ.perm_phase
#print axioms SQ.reflect_eq
#print axioms SQ.short_rev
#print axioms SQ.triple_eq
#print axioms SQ.reverse_t
#print axioms SQ.reverse_x
#print axioms SQ.read_mirror
#print axioms SQ.test_rev
#print axioms SQ.reversal
#print axioms SQ.pair_x
#print axioms SQ.pair_t
#print axioms SQ.conjecture7
#print axioms SQ.conjecture8
#print axioms SQ.conjecture9

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Digits", "Ancestors", "Mismatch", "Sums", "Contraction", "Windows", "Centers", "Approximation", "Uniform", "Means", "Recursion", "PairMeans", "Denominators", "Filtered", "Factors", "Mirror", "Conjectures"]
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
