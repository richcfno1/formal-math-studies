import Basis
import Mark
import Rates
import Credit
import Account
import Tokens
import Global
import Correction
import Stars
import Broom
import Handle
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Harmonic.Total
#print Harmonic.Minimum
#print Harmonic.proposed
#print Harmonic.index
#print Harmonic.Conjectured
#print Harmonic.Rooted
#print Harmonic.Mark
#print Harmonic.Mark.credit
#print Harmonic.Mark.surplus
#print Harmonic.Star.tree
#print Harmonic.Broom.tree
#print Harmonic.Works
#check Harmonic.counterexample
#check Harmonic.uniform
#check Harmonic.corrected
#check Harmonic.Star.exactGap
#check Harmonic.starCounter
#check Harmonic.Broom.gap
#check Harmonic.Broom.counter
#check Harmonic.sharp
#print axioms Harmonic.triangle
#print axioms Harmonic.step
#print axioms Harmonic.closer
#print axioms Harmonic.rootExists
#print axioms Harmonic.Rooted.kid
#print axioms Harmonic.Rooted.child
#print axioms Harmonic.Rooted.up
#print axioms Harmonic.Rooted.rootNbr
#print axioms Harmonic.Rooted.notChild
#print axioms Harmonic.Rooted.nbr
#print axioms Harmonic.Rooted.rootCount
#print axioms Harmonic.Rooted.count
#print axioms Harmonic.Rooted.parLarge
#print axioms Harmonic.Rooted.collect
#print axioms Harmonic.markExists
#print axioms Harmonic.Mark.totalUpper
#print axioms Harmonic.ordered
#print axioms Harmonic.bump_le
#print axioms Harmonic.drop
#print axioms Harmonic.parent0
#print axioms Harmonic.parent1
#print axioms Harmonic.floor
#print axioms Harmonic.highTop
#print axioms Harmonic.lowA
#print axioms Harmonic.lowB
#print axioms Harmonic.lowC
#print axioms Harmonic.rootC
#print axioms Harmonic.Mark.start
#print axioms Harmonic.Mark.creditMin
#print axioms Harmonic.Mark.creditReq
#print axioms Harmonic.Mark.downMin
#print axioms Harmonic.Mark.downEq
#print axioms Harmonic.Mark.downPlus
#print axioms Harmonic.Mark.noMark
#print axioms Harmonic.Mark.marked
#print axioms Harmonic.Mark.leaf
#print axioms Harmonic.Mark.nonneg
#print axioms Harmonic.Rooted.total
#print axioms Harmonic.Mark.account
#print axioms Harmonic.Mark.safe
#print axioms Harmonic.Mark.save
#print axioms Harmonic.Mark.pair
#print axioms Harmonic.Mark.rootRequest
#print axioms Harmonic.Mark.rootSelected
#print axioms Harmonic.Mark.rootNeither
#print axioms Harmonic.Mark.flagsBound
#print axioms Harmonic.Mark.tokenBound
#print axioms Harmonic.Mark.localSize
#print axioms Harmonic.Mark.countBound
#print axioms Harmonic.Mark.volReq
#print axioms Harmonic.Mark.volSelected
#print axioms Harmonic.Rooted.first
#print axioms Harmonic.cap
#print axioms Harmonic.monoGoal
#print axioms Harmonic.offset
#print axioms Harmonic.needBank
#print axioms Harmonic.Mark.reqTree
#print axioms Harmonic.Mark.reqBranch
#print axioms Harmonic.Mark.noReq
#print axioms Harmonic.Mark.remaining
#print axioms Harmonic.improved
#print axioms Harmonic.two
#print axioms Harmonic.sizes
#print axioms Harmonic.uniform
#print axioms Harmonic.identity
#print axioms Harmonic.compare
#print axioms Harmonic.corrected
#print axioms Harmonic.degreeTree
#print axioms Harmonic.Star.edge
#print axioms Harmonic.Star.center
#print axioms Harmonic.Star.leaf
#print axioms Harmonic.Star.centerD
#print axioms Harmonic.Star.leafD
#print axioms Harmonic.Star.connected
#print axioms Harmonic.Star.isTree
#print axioms Harmonic.Star.number
#print axioms Harmonic.Star.value
#print axioms Harmonic.Star.exactGap
#print axioms Harmonic.Broom.edge
#print axioms Harmonic.Broom.connected
#print axioms Harmonic.Broom.leaf
#print axioms Harmonic.Broom.leafD
#print axioms Harmonic.Broom.n0
#print axioms Harmonic.Broom.d0
#print axioms Harmonic.Broom.n1
#print axioms Harmonic.Broom.d1
#print axioms Harmonic.Broom.n2
#print axioms Harmonic.Broom.d2
#print axioms Harmonic.Broom.n3
#print axioms Harmonic.Broom.d3
#print axioms Harmonic.Broom.n4
#print axioms Harmonic.Broom.d4
#print axioms Harmonic.Broom.isTree
#print axioms Harmonic.Broom.number
#print axioms Harmonic.Broom.w0
#print axioms Harmonic.Broom.value
#print axioms Harmonic.Broom.gap
#print axioms Harmonic.Broom.counter
#print axioms Harmonic.counterexample
#print axioms Harmonic.starCounter
#print axioms Harmonic.sharp

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Mark", "Rates", "Credit", "Account", "Tokens", "Global", "Correction", "Stars", "Broom", "Handle", "Answer"]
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
