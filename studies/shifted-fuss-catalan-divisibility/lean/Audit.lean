import Blocks
import Clusters
import Spacing
import Balance
import Selection
import Carry
import Construction
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import BallotResult
#print Ballot.shell
#print Ballot.primes
#print Ballot.weight
#print Ballot.Cluster
#print Ballot.value
#print Ballot.region
#print Ballot.P
#print Ballot.identityNomial
#print Ballot.D
#check Ballot.nonsummable_weight
#check Ballot.large_shell
#check Ballot.two_clusters
#check Ballot.log_spacing
#check Ballot.counts
#check Ballot.log_balance
#check Ballot.simultaneous
#check Ballot.select_primes
#check Ballot.region_carry
#check Ballot.prescribed
#check Ballot.identity_eq
#check Ballot.strengthened
#check Ballot.conjecture_nat
#check Ballot.conjecture
#print axioms Ballot.partition_shell
#print axioms Ballot.mem_primes
#print axioms Ballot.weight_nonneg
#print axioms Ballot.nonsummable_weight
#print axioms Ballot.weight_bound
#print axioms Ballot.large_shell
#print axioms Ballot.coarse_bound
#print axioms Ballot.one_cluster
#print axioms Ballot.two_clusters
#print axioms Ballot.log_increment
#print axioms Ballot.log_element
#print axioms Ballot.log_near
#print axioms Ballot.log_spacing
#print axioms Ballot.counts
#print axioms Ballot.value_pos
#print axioms Ballot.log_value
#print axioms Ballot.cluster_bound
#print axioms Ballot.product_bound
#print axioms Ballot.log_balance
#print axioms Ballot.recover
#print axioms Ballot.simultaneous
#print axioms Ballot.select_primes
#print axioms Ballot.remainder
#print axioms Ballot.carry
#print axioms Ballot.prime_divides
#print axioms Ballot.region_carry
#print axioms Ballot.fixed_factor
#print axioms Ballot.odd_product
#print axioms Ballot.construct_n
#print axioms Ballot.large_n
#print axioms Ballot.divisibility
#print axioms Ballot.prescribed
#print axioms Ballot.identity_eq
#print axioms Ballot.strengthened
#print axioms Ballot.conjecture_nat
#print axioms Ballot.conjecture

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Blocks", "Clusters", "Spacing", "Balance", "Selection", "Carry", "Construction", "BallotResult"]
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
