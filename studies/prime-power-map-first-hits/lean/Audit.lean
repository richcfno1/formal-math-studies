import Orbit
import Count
import Conjecture
import Totient
import Sieve
import Global
import Scale
import Step
import Fibres
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Residence
#print PrimeMap.landmark
#print PrimeMap.q
#print PrimeMap.P
#print PrimeMap.S
#print PrimeMap.W
#print PrimeMap.count
#print PrimeMap.A
#print PrimeMap.H
#print PrimeMap.F
#print PrimeMap.G
#print PrimeMap.Last
#print PrimeMap.density
#print PrimeMap.Conjecture19
#print PrimeMap.Y
#print PrimeMap.U
#print PrimeMap.M
#print PrimeMap.L
#print PrimeMap.D
#print PrimeMap.Credit
#print PrimeMap.R
#print PrimeMap.frequency
#print PrimeMap.exponent
#print PrimeMap.T
#check PrimeMap.P_one
#check PrimeMap.P_power
#check PrimeMap.P_sub
#check PrimeMap.earliest
#check PrimeMap.W_landmark
#check PrimeMap.W_fix
#check PrimeMap.visits_iff
#check PrimeMap.Last.copy
#check PrimeMap.half
#check PrimeMap.half_sharp
#check PrimeMap.density_eq
#check PrimeMap.not_sparse
#check PrimeMap.no_negative_power
#check PrimeMap.refuted
#check PrimeMap.small_phi
#check PrimeMap.A_local
#check PrimeMap.A_global
#check PrimeMap.total_error
#check PrimeMap.propagate
#check PrimeMap.stage
#check PrimeMap.fibre_bound
#check PrimeMap.frequency_lower
#check PrimeMap.support
#check PrimeMap.density_upper
#check PrimeMap.T_reaches
#check PrimeMap.T_min
#check PrimeMap.time_power
#check PrimeMap.time_fibres
#check PrimeMap.mean_bound
#print axioms PrimeMap.q_le
#print axioms PrimeMap.q_landmark
#print axioms PrimeMap.q_ge
#print axioms PrimeMap.q_ge_two
#print axioms PrimeMap.above
#print axioms PrimeMap.P_one
#print axioms PrimeMap.P_power
#print axioms PrimeMap.P_sub
#print axioms PrimeMap.P_bounds
#print axioms PrimeMap.reaches
#print axioms PrimeMap.S_pos
#print axioms PrimeMap.W_landmark
#print axioms PrimeMap.earliest
#print axioms PrimeMap.W_fix
#print axioms PrimeMap.W_step
#print axioms PrimeMap.W_copy
#print axioms PrimeMap.visits_iff
#print axioms PrimeMap.count_zero
#print axioms PrimeMap.count_mono
#print axioms PrimeMap.count_sum
#print axioms PrimeMap.count_succ
#print axioms PrimeMap.count_tail
#print axioms PrimeMap.last_exists
#print axioms PrimeMap.Last.copy
#print axioms PrimeMap.Last.inc
#print axioms PrimeMap.G_pos
#print axioms PrimeMap.G_copy
#print axioms PrimeMap.half
#print axioms PrimeMap.half_sharp
#print axioms PrimeMap.complement
#print axioms PrimeMap.density_eq
#print axioms PrimeMap.density_half
#print axioms PrimeMap.not_sparse
#print axioms PrimeMap.no_negative_power
#print axioms PrimeMap.refuted
#print axioms PrimeMap.phi_div
#print axioms PrimeMap.band
#print axioms PrimeMap.bands
#print axioms PrimeMap.small_phi
#print axioms PrimeMap.spare
#print axioms PrimeMap.separates
#print axioms PrimeMap.exceptions
#print axioms PrimeMap.A_split
#print axioms PrimeMap.A_add
#print axioms PrimeMap.A_mono
#print axioms PrimeMap.A_block
#print axioms PrimeMap.A_many
#print axioms PrimeMap.A_local
#print axioms PrimeMap.A_contains
#print axioms PrimeMap.central_lower
#print axioms PrimeMap.central_upper
#print axioms PrimeMap.A_global
#print axioms PrimeMap.ylarge
#print axioms PrimeMap.ypow
#print axioms PrimeMap.next
#print axioms PrimeMap.eight
#print axioms PrimeMap.upow
#print axioms PrimeMap.L_pos
#print axioms PrimeMap.total_error
#print axioms PrimeMap.D_size
#print axioms PrimeMap.D_double
#print axioms PrimeMap.D_pos
#print axioms PrimeMap.initial_credit
#print axioms PrimeMap.Credit.bound
#print axioms PrimeMap.Credit.good
#print axioms PrimeMap.Credit.small
#print axioms PrimeMap.Credit.big
#print axioms PrimeMap.propagate
#print axioms PrimeMap.R_pos
#print axioms PrimeMap.stage
#print axioms PrimeMap.fibre_bound
#print axioms PrimeMap.frequency_lower
#print axioms PrimeMap.support
#print axioms PrimeMap.density_upper
#print axioms PrimeMap.exponent_pow
#print axioms PrimeMap.power_steps
#print axioms PrimeMap.landmark_time
#print axioms PrimeMap.landmark_min
#print axioms PrimeMap.T_reaches
#print axioms PrimeMap.T_min
#print axioms PrimeMap.time_power
#print axioms PrimeMap.time_fibres
#print axioms PrimeMap.mean_bound

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Orbit", "Count", "Conjecture", "Totient", "Sieve", "Global", "Scale", "Step", "Fibres", "Residence"]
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
