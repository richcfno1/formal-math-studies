import Basis
import Center
import Full
import Tail
import Polynomial
import Narrow
import Wide
import Limit
import Rates
import Cutoff
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Bins

#print Bins.w
#print Bins.Z
#print Bins.prob
#print Bins.mean
#print Bins.moment
#print Bins.V
#print Bins.Q
#print Bins.total
#print Bins.z
#print Bins.M
#print Bins.P
#print Bins.Narrow
#print Bins.A
#print Bins.R
#print Bins.L
#print Bins.Lyapunov
#print Bins.Rate
#print Bins.cutoff
#print Bins.choices
#print Bins.Conjecture33
#check Bins.zp
#check Bins.dist
#check Bins.center
#check Bins.tangent
#check Bins.shift
#check Bins.reflect
#check Bins.fold
#check Bins.pascal
#check Bins.m2
#check Bins.m4
#check Bins.m6
#check Bins.polynomial
#check Bins.estimate
#check Bins.full_distance
#check Bins.wide_fourth
#check Bins.wide_variance
#check Bins.adjacent
#check Bins.ratio
#check Bins.narrow_mass
#check Bins.shift_weight
#check Bins.narrow_fourth
#check Bins.narrow_variance
#check Bins.conversion
#check Bins.sufficient
#check Bins.wide_rate
#check Bins.narrow_rate
#check Bins.above
#check Bins.below
#check Bins.count
#check Bins.all_choices
#check Bins.probability
#check Bins.rate
#check Bins.real_cutoff
#check Bins.natural
#check Bins.journal
#print axioms Bins.wn
#print axioms Bins.zp
#print axioms Bins.dist
#print axioms Bins.mn
#print axioms Bins.mq
#print axioms Bins.tv
#print axioms Bins.tq
#print axioms Bins.total_add
#print axioms Bins.total_sub
#print axioms Bins.scale
#print axioms Bins.constant
#print axioms Bins.mono
#print axioms Bins.center
#print axioms Bins.tangent
#print axioms Bins.shift
#print axioms Bins.second
#print axioms Bins.longer
#print axioms Bins.reflect
#print axioms Bins.fold
#print axioms Bins.pascal
#print axioms Bins.mass
#print axioms Bins.evolve
#print axioms Bins.m2
#print axioms Bins.m4
#print axioms Bins.m6
#print axioms Bins.polynomial
#print axioms Bins.folded
#print axioms Bins.estimate
#print axioms Bins.lower
#print axioms Bins.full_distance
#print axioms Bins.half_mass
#print axioms Bins.mass_le
#print axioms Bins.wide_fourth
#print axioms Bins.wide_variance
#print axioms Bins.adjacent
#print axioms Bins.ratio
#print axioms Bins.narrow_mass
#print axioms Bins.shift_weight
#print axioms Bins.increment
#print axioms Bins.narrow_fourth
#print axioms Bins.last_ratio
#print axioms Bins.entry
#print axioms Bins.narrow_variance
#print axioms Bins.an
#print axioms Bins.progress
#print axioms Bins.conversion
#print axioms Bins.bound
#print axioms Bins.sufficient
#print axioms Bins.cap
#print axioms Bins.wide_sum
#print axioms Bins.wide_rate
#print axioms Bins.narrow_sum
#print axioms Bins.narrow_rate
#print axioms Bins.floors
#print axioms Bins.above
#print axioms Bins.factor_id
#print axioms Bins.narrow_rows
#print axioms Bins.below
#print axioms Bins.count
#print axioms Bins.all_choices
#print axioms Bins.probability
#print axioms Bins.rate
#print axioms Bins.real_cutoff
#print axioms Bins.natural
#print axioms Bins.journal

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Center", "Full", "Tail", "Polynomial", "Narrow", "Wide", "Limit", "Rates", "Cutoff", "Journal"]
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
