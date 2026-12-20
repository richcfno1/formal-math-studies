import Steps
import Masks
import Binomial
import Current
import Flux
import Stein
import Anchor
import Encoding
import Tests
import Bijection
import Difference
import Physical
import Transport
import Expansion
import Mean
import Centered
import Identity
import Parity
import Gaussian
import Variance
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Conjecture
#print Zigzag.a
#print Zigzag.b
#print Zigzag.width
#print Zigzag.altitude
#print Zigzag.signs
#print Zigzag.paths
#print Zigzag.W
#print Zigzag.mass
#print Zigzag.avg
#print Zigzag.expectedSteps
#print Zigzag.X
#print Zigzag.Y
#print Zigzag.select
#print Zigzag.C
#print Zigzag.upN
#print Zigzag.dnN
#print Zigzag.s
#print Zigzag.t
#print Zigzag.r
#print Zigzag.up
#print Zigzag.dn
#print Zigzag.E
#print Zigzag.q
#print Zigzag.L
#print Zigzag.slope
#print Zigzag.G
#print Zigzag.T
#print Zigzag.nextTest
#print Zigzag.iterate
#print Zigzag.coeff
#print Zigzag.J
#print Zigzag.dJ
#print Zigzag.R
#print Zigzag.alpha
#print Zigzag.beta
#print Zigzag.sigma
#print Zigzag.Z
#print Zigzag.centered
#print Zigzag.M
#print Zigzag.tilted
#print Zigzag.factor
#print Zigzag.residual
#print Zigzag.side
#print Zigzag.limitFactor
#print Zigzag.gauss
#print Zigzag.centeredMoment
#print Zigzag.variance
#print Zigzag.knight
#print Zigzag.direction
#print Zigzag.step
#print Zigzag.decode
#print Zigzag.Walk
#print Zigzag.encode
#print Zigzag.walks
#print Zigzag.pathMean
#check Zigzag.path_iff
#check Zigzag.walks_mem
#check Zigzag.count_walks
#check Zigzag.walk_width
#check Zigzag.mass_pos
#check Zigzag.W_count
#check Zigzag.moment_orders
#check Zigzag.mean_correction
#check Zigzag.variance_limit
#check Zigzag.gaussian_moments
#check Zigzag.conjecture_3_1
#check Zigzag.conjecture_by_paths
#print axioms Zigzag.paths_iff
#print axioms Zigzag.W_nonneg
#print axioms Zigzag.support
#print axioms Zigzag.W_small
#print axioms Zigzag.sel_mem
#print axioms Zigzag.sel_card
#print axioms Zigzag.masks
#print axioms Zigzag.W_count
#print axioms Zigzag.mass_pos
#print axioms Zigzag.binomial_step
#print axioms Zigzag.C_step
#print axioms Zigzag.X_step
#print axioms Zigzag.Y_step
#print axioms Zigzag.W_form
#print axioms Zigzag.current
#print axioms Zigzag.s_bounds
#print axioms Zigzag.t_pos
#print axioms Zigzag.t_le
#print axioms Zigzag.r_mem
#print axioms Zigzag.s_next
#print axioms Zigzag.coordinates
#print axioms Zigzag.scaled
#print axioms Zigzag.up_scale
#print axioms Zigzag.dn_scale
#print axioms Zigzag.balance
#print axioms Zigzag.shift_sum
#print axioms Zigzag.stein
#print axioms Zigzag.E_bound
#print axioms Zigzag.q_sq
#print axioms Zigzag.q_pos
#print axioms Zigzag.L_min
#print axioms Zigzag.L_pos
#print axioms Zigzag.L_diff
#print axioms Zigzag.L_at
#print axioms Zigzag.slope_at
#print axioms Zigzag.kernel
#print axioms Zigzag.test_neg
#print axioms Zigzag.test_sub
#print axioms Zigzag.test_div
#print axioms Zigzag.test_pow
#print axioms Zigzag.test_inv
#print axioms Zigzag.test_up
#print axioms Zigzag.test_G
#print axioms Zigzag.test_slope
#print axioms Zigzag.test_bound
#print axioms Zigzag.E_uniform
#print axioms Zigzag.test_at
#print axioms Zigzag.test_shift
#print axioms Zigzag.L_recip
#print axioms Zigzag.difference
#print axioms Zigzag.split_at
#print axioms Zigzag.test_T
#print axioms Zigzag.transport
#print axioms Zigzag.reduction
#print axioms Zigzag.E_first
#print axioms Zigzag.reduce_next
#print axioms Zigzag.expansion
#print axioms Zigzag.all_orders
#print axioms Zigzag.moment_orders
#print axioms Zigzag.J_shift
#print axioms Zigzag.test_J
#print axioms Zigzag.test_dJ
#print axioms Zigzag.test_R
#print axioms Zigzag.R_at
#print axioms Zigzag.first_exact
#print axioms Zigzag.expected_normalized
#print axioms Zigzag.expected_exact
#print axioms Zigzag.mean_correction
#print axioms Zigzag.avg_add
#print axioms Zigzag.avg_mul
#print axioms Zigzag.avg_sum
#print axioms Zigzag.residual_avg
#print axioms Zigzag.sigma_mul
#print axioms Zigzag.scale
#print axioms Zigzag.Z_shift
#print axioms Zigzag.bin_shift
#print axioms Zigzag.residual_value
#print axioms Zigzag.moment_identity
#print axioms Zigzag.tilted_at
#print axioms Zigzag.side_event
#print axioms Zigzag.join_sides
#print axioms Zigzag.sigma_limit
#print axioms Zigzag.side_first
#print axioms Zigzag.factor_limit
#print axioms Zigzag.sum_limitFactor
#print axioms Zigzag.gauss_step
#print axioms Zigzag.side_moments
#print axioms Zigzag.Z_eq
#print axioms Zigzag.gaussian_moments
#print axioms Zigzag.centered_one
#print axioms Zigzag.variance_relation
#print axioms Zigzag.variance_limit
#print axioms Zigzag.pair_split
#print axioms Zigzag.step_sums
#print axioms Zigzag.decode_even
#print axioms Zigzag.decode_odd
#print axioms Zigzag.endpoint
#print axioms Zigzag.moves
#print axioms Zigzag.directions
#print axioms Zigzag.walk_of_mem
#print axioms Zigzag.step_long
#print axioms Zigzag.recode
#print axioms Zigzag.knight_ext
#print axioms Zigzag.decode_encode
#print axioms Zigzag.encode_mem
#print axioms Zigzag.path_iff
#print axioms Zigzag.walks_mem
#print axioms Zigzag.walk_width
#print axioms Zigzag.count_walks
#print axioms Zigzag.pathMean_eq
#print axioms Zigzag.alpha_eq
#print axioms Zigzag.correction_limit
#print axioms Zigzag.rate_limit
#print axioms Zigzag.conjecture_3_1
#print axioms Zigzag.conjecture_by_paths

#check Zigzag.correction_limit

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Steps", "Masks", "Binomial", "Current", "Flux", "Stein", "Anchor", "Encoding", "Tests", "Bijection", "Difference", "Physical", "Transport", "Expansion", "Mean", "Centered", "Identity", "Parity", "Gaussian", "Variance", "Conjecture"]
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
