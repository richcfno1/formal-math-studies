import Signature
import Cut
import Counts
import Index
import Formula
import Right
import Hill
import Barrier
import Witnesses
import Classify
import OddGap
import Splitting
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Shevelev
#print Up.Uses
#print Up.Matches
#print Up.perms
#print Up.IsUp
#print Up.TwoZeros
#print Up.First
#print Up.Second
#print Up.index
#print Up.strip
#print Up.tail
#print Up.height
#print Up.core
#print Up.poly
#print Up.value
#print Up.hill
#print Up.Alone
#print Up.Pair
#check Up.free_mem
#check Up.fiber_card
#check Up.cut
#check Up.initial
#check Up.one_gap
#check Up.bit
#check Up.size
#check Up.holes
#check Up.count_index
#check Up.family
#check Up.root_iff
#check Up.at_top
#check Up.right_unique
#check Up.integral
#check Up.irrational_between
#check Up.tangent
#check Up.no_three
#check Up.low
#check Up.small
#check Up.middle
#check Up.ridge
#check Up.negative_unit
#check Up.alone
#check Up.threshold
#check Up.large
#check Up.boundary
#check Up.odd_gap
#check Up.three_split
#check Up.not_two_split
#check Up.long_gap
#check Up.classification
#check Up.unique
#check Up.index_classification
#check Up.quadratic
#check Up.simultaneous
#check Up.unbounded
#check Up.conjecture_one
#check Up.conjecture_two
#print axioms Up.Uses.length
#print axioms Up.Uses.mem
#print axioms Up.mem_perms
#print axioms Up.uses_sort
#print axioms Up.Uses.split
#print axioms Up.Uses.join
#print axioms Up.sorted_iff
#print axioms Up.free_mem
#print axioms Up.fiber_card
#print axioms Up.cut
#print axioms Up.initial
#print axioms Up.one_gap
#print axioms Up.bit
#print axioms Up.size
#print axioms Up.holes
#print axioms Up.count_index
#print axioms Up.height_pos
#print axioms Up.falling
#print axioms Up.strip_eval
#print axioms Up.product_eval
#print axioms Up.scale
#print axioms Up.family
#print axioms Up.core_eval
#print axioms Up.root_iff
#print axioms Up.core_monic
#print axioms Up.split_iff
#print axioms Up.run_factorial
#print axioms Up.run_succ
#print axioms Up.run_pos
#print axioms Up.run_mono
#print axioms Up.run_bound
#print axioms Up.at_top
#print axioms Up.right_unique
#print axioms Up.value_zero
#print axioms Up.integral
#print axioms Up.irrational_between
#print axioms Up.left_value
#print axioms Up.step
#print axioms Up.continuous_hill
#print axioms Up.factor
#print axioms Up.positive
#print axioms Up.log_hill
#print axioms Up.log_linear
#print axioms Up.tangent
#print axioms Up.no_three
#print axioms Up.hill_bound
#print axioms Up.hill_bound'
#print axioms Up.right_edge
#print axioms Up.first_edge
#print axioms Up.low
#print axioms Up.barrier
#print axioms Up.small
#print axioms Up.height_step
#print axioms Up.height_strict
#print axioms Up.propagate
#print axioms Up.middle
#print axioms Up.ridge
#print axioms Up.negative_unit
#print axioms Up.even_location
#print axioms Up.alone
#print axioms Up.two_known
#print axioms Up.two_cross
#print axioms Up.threshold
#print axioms Up.large
#print axioms Up.boundary
#print axioms Up.neg_mono
#print axioms Up.odd_gap
#print axioms Up.root
#print axioms Up.many
#print axioms Up.one_split
#print axioms Up.two_split
#print axioms Up.three_split
#print axioms Up.measure
#print axioms Up.nonempty
#print axioms Up.not_two_split
#print axioms Up.long_gap
#print axioms Up.classification
#print axioms Up.unique
#print axioms Up.index_classification
#print axioms Up.quadratic
#print axioms Up.simultaneous
#print axioms Up.unbounded
#print axioms Up.conjecture_one
#print axioms Up.conjecture_two

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Signature", "Cut", "Counts", "Index", "Formula", "Right", "Hill", "Barrier", "Witnesses", "Classify", "OddGap", "Splitting", "Shevelev"]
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
