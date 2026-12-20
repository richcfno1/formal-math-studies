import Subsequences
import Masks
import Law
import Quadratics
import Products
import Triples
import Orders
import Realization
import Lower
import Average
import BaseCase
import ArbitraryPrime
import SiteCodes
import Bound
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Asymptotic
#print Permutations.Perm
#print Permutations.Common
#print Permutations.lengths
#print Permutations.lcs
#print Permutations.Probability
#print Permutations.expected
#print Permutations.Conjecture
#print Permutations.law
#print Permutations.F
#print Permutations.Quad
#print Permutations.Mask
#print Permutations.Seed
#print Permutations.N
#print Permutations.rank
#print Permutations.capacity
#print Permutations.pack
#print Permutations.value
#print Permutations.slope
#print Permutations.binary
#print Permutations.ord
#print Permutations.key
#print Permutations.label
#print Permutations.word
#print Permutations.distinctCode
#print Permutations.sameCode
#print Permutations.extra
#print Permutations.witness
#print Permutations.Coded
#print Permutations.Rated
#print Permutations.Prime.score
#print Permutations.Prime.surcharge
#print Permutations.Prefix
#print Permutations.height
#print Permutations.levels
#check Permutations.mask_sum
#check Permutations.pair_inj
#check Permutations.slope_sum
#check Permutations.two_sites
#check Permutations.common_bounded
#check Permutations.lcs_attained
#check Permutations.lcs_le
#check Permutations.sorted_order
#check Permutations.symbols
#check Permutations.distinct_sites
#check Permutations.same_site
#check Permutations.normalized
#check Permutations.integrate_iid
#check Permutations.by_rows
#check Permutations.sum_extra
#check Permutations.row_bound
#check Permutations.witness_probability
#check Permutations.small_expected
#check Permutations.sqrt_bound
#check Permutations.conjecture9_false
#check Permutations.rated_mul
#check Permutations.rated_power
#check Permutations.rated_restrict
#check Permutations.realize
#check Permutations.rated_127
#check Permutations.Prime.lift_rated
#check Permutations.cube_rated
#check Permutations.finite_bound
#check Permutations.triple
#check Permutations.lower
#check Permutations.power_budget
#check Permutations.eventual_budget
#check Permutations.prime_cube_upper
#check Permutations.bertrand_cube
#check Permutations.cube_root_order
#print axioms Permutations.same_bits
#print axioms Permutations.digit_le
#print axioms Permutations.digit_inj
#print axioms Permutations.digit_pair
#print axioms Permutations.rank_lt
#print axioms Permutations.rank_inj
#print axioms Permutations.pack_lt
#print axioms Permutations.pair_inj
#print axioms Permutations.card_masks
#print axioms Permutations.mask_sum
#print axioms Permutations.reconstruct
#print axioms Permutations.slope_sum
#print axioms Permutations.slope_diff
#print axioms Permutations.two_sites
#print axioms Permutations.binary_inj
#print axioms Permutations.ord_lt
#print axioms Permutations.ord_inj
#print axioms Permutations.first_le
#print axioms Permutations.second_le
#print axioms Permutations.third_le
#print axioms Permutations.key_inj
#print axioms Permutations.common_bounded
#print axioms Permutations.mem_lengths
#print axioms Permutations.lcs_le
#print axioms Permutations.lcs_attained
#print axioms Permutations.exists_sorted
#print axioms Permutations.size_symbols
#print axioms Permutations.sorted_order
#print axioms Permutations.increasing
#print axioms Permutations.symbols
#print axioms Permutations.count_by
#print axioms Permutations.distinct_sites
#print axioms Permutations.same_site
#print axioms Permutations.integrate
#print axioms Permutations.normalized
#print axioms Permutations.integrate_iid
#print axioms Permutations.by_rows
#print axioms Permutations.size_seeds
#print axioms Permutations.charge
#print axioms Permutations.sum_extra
#print axioms Permutations.combine
#print axioms Permutations.row_bound
#print axioms Permutations.witness_probability
#print axioms Permutations.small_expected
#print axioms Permutations.sqrt_bound
#print axioms Permutations.failure_at
#print axioms Permutations.conjecture9_false
#print axioms Permutations.code_from
#print axioms Permutations.lex_first
#print axioms Permutations.lex_second
#print axioms Permutations.row_product
#print axioms Permutations.rated_mul
#print axioms Permutations.singleton_rated
#print axioms Permutations.rated_power
#print axioms Permutations.rated_restrict
#print axioms Permutations.coded_length
#print axioms Permutations.realize
#print axioms Permutations.distinct_rated
#print axioms Permutations.same_rated
#print axioms Permutations.combine_self
#print axioms Permutations.row_cost
#print axioms Permutations.make_rated
#print axioms Permutations.rated_127
#print axioms Permutations.Prime.two_nonzero
#print axioms Permutations.Prime.reconstruct
#print axioms Permutations.Prime.slope_sum
#print axioms Permutations.Prime.slope_diff
#print axioms Permutations.Prime.two_sites
#print axioms Permutations.Prime.top
#print axioms Permutations.Prime.middle
#print axioms Permutations.Prime.bottom
#print axioms Permutations.Prime.score_inj
#print axioms Permutations.Prime.two_codes
#print axioms Permutations.Prime.one_code
#print axioms Permutations.Prime.coded_up
#print axioms Permutations.Prime.uniform_code
#print axioms Permutations.Prime.total
#print axioms Permutations.Prime.cost
#print axioms Permutations.Prime.lift_rated
#print axioms Permutations.cube_rated
#print axioms Permutations.finite_bound
#print axioms Permutations.into_common
#print axioms Permutations.mem_past
#print axioms Permutations.prefix_exists
#print axioms Permutations.append_strict
#print axioms Permutations.height_lt
#print axioms Permutations.rises
#print axioms Permutations.disagree
#print axioms Permutations.triple
#print axioms Permutations.mean3
#print axioms Permutations.some_le
#print axioms Permutations.some_three
#print axioms Permutations.lower
#print axioms Permutations.power_budget
#print axioms Permutations.eventual_budget
#print axioms Permutations.prime_cube_upper
#print axioms Permutations.bertrand_cube
#print axioms Permutations.cube_root_order

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Subsequences", "Masks", "Law", "Quadratics", "Products", "Triples", "Orders", "Realization", "Lower", "Average", "BaseCase", "ArbitraryPrime", "SiteCodes", "Bound", "Asymptotic"]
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
