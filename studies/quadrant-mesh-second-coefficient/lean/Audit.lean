import Basis
import Split
import Score
import Family
import Counting
import BaseRow
import Diagonal
import Series
import Edge
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Quadrant

#print Quadrant.Avoid
#print Quadrant.Valid
#print Quadrant.lift
#print Quadrant.join
#print Quadrant.family
#print Quadrant.Hit
#print Quadrant.scan
#print Quadrant.score
#print Quadrant.Q
#print Quadrant.term
#print Quadrant.A
#print Quadrant.B
#print Quadrant.cross
#print Quadrant.F
#print Quadrant.G
#print Quadrant.D
#print Quadrant.H
#print Quadrant.answer
#print Quadrant.Second
#check Quadrant.info
#check Quadrant.joined
#check Quadrant.decompose
#check Quadrant.split_score
#check Quadrant.belongs
#check Quadrant.join_unique
#check Quadrant.convolution
#check Quadrant.size
#check Quadrant.score_bound
#check Quadrant.cap
#check Quadrant.recursion
#check Quadrant.base_high
#check Quadrant.base_next
#check Quadrant.a_step
#check Quadrant.b_step
#check Quadrant.series_A
#check Quadrant.series_B
#check Quadrant.expansion
#check Quadrant.transfer
#check Quadrant.same_series
#check Quadrant.same
#check Quadrant.cross_next
#check Quadrant.high
#check Quadrant.next_balance
#check Quadrant.closed
#check Quadrant.distribution
#check Quadrant.first_two
#check Quadrant.formula
#check Quadrant.journal
#check Quadrant.coefficient_count
#check Quadrant.exact_count
#check Quadrant.boundary
#check Quadrant.constant_range
#print axioms Quadrant.info
#print axioms Quadrant.cut
#print axioms Quadrant.avoid_blocks
#print axioms Quadrant.avoid_join
#print axioms Quadrant.lift_inj
#print axioms Quadrant.lift_avoid
#print axioms Quadrant.joined
#print axioms Quadrant.decompose
#print axioms Quadrant.scan_lift
#print axioms Quadrant.prefix_scan
#print axioms Quadrant.suffix_scan
#print axioms Quadrant.split_score
#print axioms Quadrant.small_scan
#print axioms Quadrant.belongs
#print axioms Quadrant.empty
#print axioms Quadrant.join_unique
#print axioms Quadrant.pair_mem
#print axioms Quadrant.convolution
#print axioms Quadrant.cat
#print axioms Quadrant.size
#print axioms Quadrant.score_bound
#print axioms Quadrant.cap
#print axioms Quadrant.tiny
#print axioms Quadrant.recursion
#print axioms Quadrant.base_zero
#print axioms Quadrant.base_one
#print axioms Quadrant.base_split
#print axioms Quadrant.base_cap
#print axioms Quadrant.base_high
#print axioms Quadrant.base_next
#print axioms Quadrant.a_zero
#print axioms Quadrant.a_small
#print axioms Quadrant.b_small
#print axioms Quadrant.a_bound
#print axioms Quadrant.b_bound
#print axioms Quadrant.a_step
#print axioms Quadrant.b_step
#print axioms Quadrant.product_coeff
#print axioms Quadrant.series_A
#print axioms Quadrant.series_B
#print axioms Quadrant.star
#print axioms Quadrant.star_mul
#print axioms Quadrant.expansion
#print axioms Quadrant.tail_sum
#print axioms Quadrant.transfer
#print axioms Quadrant.same_series
#print axioms Quadrant.same
#print axioms Quadrant.cross_high
#print axioms Quadrant.high
#print axioms Quadrant.cross_next
#print axioms Quadrant.next_balance
#print axioms Quadrant.closed
#print axioms Quadrant.cat_inc
#print axioms Quadrant.cat_pos
#print axioms Quadrant.distribution
#print axioms Quadrant.first_two
#print axioms Quadrant.formula
#print axioms Quadrant.answer_pos
#print axioms Quadrant.journal
#print axioms Quadrant.coefficient_count
#print axioms Quadrant.exact_count
#print axioms Quadrant.cat_strict
#print axioms Quadrant.boundary
#print axioms Quadrant.constant_range

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Split", "Score", "Family", "Counting", "BaseRow", "Diagonal", "Series", "Edge", "Journal"]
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
