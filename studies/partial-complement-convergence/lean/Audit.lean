import Orbit
import Test
import Border
import Advance
import Rate
import Slope
import Dual
import Rank
import Convergence
import Prefix
import Witness
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Brown
#print Dispersion.R
#print Dispersion.miss
#print Dispersion.star
#print Dispersion.T
#print Dispersion.gap
#print Dispersion.area
#print Dispersion.Step
#print Dispersion.Rect
#print Dispersion.Front
#print Dispersion.time
#print Dispersion.Dual
#print Dispersion.down
#print Dispersion.up
#print Dispersion.rank
#print Dispersion.leftRank
#print Dispersion.limit
#print Dispersion.second
#print Dispersion.Conjecture51
#print Dispersion.Conjecture52
#print Dispersion.Conjecture53
#print Dispersion.Conjecture54
#print Dispersion.Conjecture55
#check Dispersion.R.rank_test
#check Dispersion.R.crossing
#check Dispersion.Rect.lean_left
#check Dispersion.Rect.extend
#check Dispersion.Front.steady
#check Dispersion.Front.advance
#check Dispersion.Pair.front
#check Dispersion.Front.aspect
#check Dispersion.Pair.cross
#check Dispersion.Pair.limit
#check Dispersion.Pair.interpret
#check Dispersion.Dual.step
#check Dispersion.Dual.regular
#check Dispersion.Dual.transpose
#check Dispersion.opposite
#check Dispersion.rank_T
#check Dispersion.leftRank_T
#check Dispersion.left_limit
#check Dispersion.R.dual
#check Dispersion.R.cycle
#check Dispersion.R.even_stable
#check Dispersion.R.odd_stable
#check Dispersion.R.even_tendsto
#check Dispersion.R.odd_tendsto
#check Dispersion.R.shape
#check Dispersion.convergence
#check Dispersion.fixed_iff
#check Dispersion.cutoff
#check Dispersion.rigidity
#check Dispersion.one_short
#check Dispersion.repair
#check Dispersion.conjecture51
#check Dispersion.conjecture52
#check Dispersion.conjecture53
#check Dispersion.conjecture54
#print axioms Dispersion.R.inf
#print axioms Dispersion.R.pos
#print axioms Dispersion.R.star_zero
#print axioms Dispersion.occ_mono
#print axioms Dispersion.R.occ_val
#print axioms Dispersion.R.occ_lt
#print axioms Dispersion.R.occ_star
#print axioms Dispersion.R.separate
#print axioms Dispersion.R.star_gt
#print axioms Dispersion.R.iter_pos
#print axioms Dispersion.R.transpose
#print axioms Dispersion.R.total
#print axioms Dispersion.R.rank_test
#print axioms Dispersion.R.crossing
#print axioms Dispersion.Step.unbounded
#print axioms Dispersion.next
#print axioms Dispersion.R.evens
#print axioms Dispersion.R.odds
#print axioms Dispersion.R.paired
#print axioms Dispersion.area_succ
#print axioms Dispersion.origin
#print axioms Dispersion.Rect.flip
#print axioms Dispersion.Rect.lower
#print axioms Dispersion.Rect.lean_left
#print axioms Dispersion.Rect.extend
#print axioms Dispersion.fixed
#print axioms Dispersion.Front.swap
#print axioms Dispersion.Front.start
#print axioms Dispersion.Front.left
#print axioms Dispersion.Front.right
#print axioms Dispersion.Step.monotone
#print axioms Dispersion.Pair.monoA
#print axioms Dispersion.Front.extend
#print axioms Dispersion.Front.testA
#print axioms Dispersion.Front.testB
#print axioms Dispersion.Front.steady
#print axioms Dispersion.Front.advance
#print axioms Dispersion.Pair.front
#print axioms Dispersion.Step.initial
#print axioms Dispersion.Step.round
#print axioms Dispersion.Pair.constA
#print axioms Dispersion.Pair.constB
#print axioms Dispersion.Front.aspect
#print axioms Dispersion.Front.reaches
#print axioms Dispersion.Pair.stableA
#print axioms Dispersion.Pair.stableB
#print axioms Dispersion.Pair.cross
#print axioms Dispersion.Pair.limit
#print axioms Dispersion.Pair.interval
#print axioms Dispersion.Pair.sep
#print axioms Dispersion.Pair.sandwich
#print axioms Dispersion.Pair.pos
#print axioms Dispersion.Pair.interpret
#print axioms Dispersion.recover
#print axioms Dispersion.gap_integral
#print axioms Dispersion.Dual.flip
#print axioms Dispersion.Dual.below
#print axioms Dispersion.Dual.above
#print axioms Dispersion.twice
#print axioms Dispersion.Dual.upper
#print axioms Dispersion.Dual.lower
#print axioms Dispersion.Dual.step
#print axioms Dispersion.Step.unique
#print axioms Dispersion.Dual.regular
#print axioms Dispersion.Dual.transpose
#print axioms Dispersion.down_bounds
#print axioms Dispersion.up_bounds
#print axioms Dispersion.opposite
#print axioms Dispersion.opposite_left
#print axioms Dispersion.rank_R
#print axioms Dispersion.leftRank_R
#print axioms Dispersion.rank_T
#print axioms Dispersion.leftRank_T
#print axioms Dispersion.left_gap
#print axioms Dispersion.left_limit
#print axioms Dispersion.R.dual
#print axioms Dispersion.R.cycle
#print axioms Dispersion.R.even_stable
#print axioms Dispersion.R.odd_stable
#print axioms Dispersion.R.even_tendsto
#print axioms Dispersion.R.odd_tendsto
#print axioms Dispersion.R.shape
#print axioms Dispersion.convergence
#print axioms Dispersion.fixed_iff
#print axioms Dispersion.star_prefix
#print axioms Dispersion.agreement
#print axioms Dispersion.R.last
#print axioms Dispersion.cutoff
#print axioms Dispersion.rank_dual
#print axioms Dispersion.rigidity
#print axioms Dispersion.unit_lower
#print axioms Dispersion.one_short
#print axioms Dispersion.eventual_tail
#print axioms Dispersion.witness
#print axioms Dispersion.bracket
#print axioms Dispersion.trial
#print axioms Dispersion.ref_one
#print axioms Dispersion.ref_half
#print axioms Dispersion.repair
#print axioms Dispersion.conjecture51
#print axioms Dispersion.conjecture52
#print axioms Dispersion.conjecture53
#print axioms Dispersion.convex_witness
#print axioms Dispersion.conjecture54

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Orbit", "Test", "Border", "Advance", "Rate", "Slope", "Dual", "Rank", "Convergence", "Prefix", "Witness", "Brown"]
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
