import Crucial.Words
import Crucial.Orientation
import Crucial.Projection
import Crucial.Witness
import Crucial.Finite
import Crucial.Sharp
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Crucial

#print Crucial.Run
#print Crucial.Completion
#print Crucial.Free
#print Crucial.Weak
#print Crucial.Strong
#print Crucial.Least
#print Crucial.Rare
#print Crucial.Chain
#print Crucial.Failure
#print Crucial.Journal
#print Crucial.witness
#print Crucial.width
#check Crucial.journal
#check Crucial.refutation
#check Crucial.sharp
#check Crucial.minimum
#check Crucial.Chain.rigid
#check Crucial.Chain.last
#print axioms Crucial.cumulative
#print axioms Crucial.Run.rev
#print axioms Crucial.free_forward
#print axioms Crucial.completion_forward
#print axioms Crucial.exclusive
#print axioms Crucial.Chain.tally
#print axioms Crucial.Chain.ordered
#print axioms Crucial.Chain.cap
#print axioms Crucial.Chain.member
#print axioms Crucial.disjoint
#print axioms Crucial.Chain.good
#print axioms Crucial.classified
#print axioms Crucial.Chain.rigid
#print axioms Crucial.Chain.align
#print axioms Crucial.Chain.last
#print axioms Crucial.Chain.bound
#print axioms Crucial.runB_iff
#print axioms Crucial.freeB_ok
#print axioms Crucial.uniqueB_ok
#print axioms Crucial.witness_free
#print axioms Crucial.witness_unique
#print axioms Crucial.witness_strong
#print axioms Crucial.witness_failure
#print axioms Crucial.journal
#print axioms Crucial.refutation
#print axioms Crucial.sharp
#print axioms Crucial.minimum

#check Crucial.Chain.diagonal
#print axioms Crucial.Chain.diagonal

#check Crucial.Chain.sep
#print axioms Crucial.Chain.sep

#check Crucial.Chain.total
#print axioms Crucial.Chain.total

#check Crucial.col_get
#print axioms Crucial.col_get

#check Crucial.f2
#print axioms Crucial.f2

#check Crucial.f3
#print axioms Crucial.f3

#check Crucial.f4
#print axioms Crucial.f4

#check Crucial.f5
#print axioms Crucial.f5

#check Crucial.f6
#print axioms Crucial.f6

#check Crucial.f7
#print axioms Crucial.f7

#check Crucial.f8
#print axioms Crucial.f8

#check Crucial.four_counts
#print axioms Crucial.four_counts

#check Crucial.freq_mono
#print axioms Crucial.freq_mono

#check Crucial.freq_reverse
#print axioms Crucial.freq_reverse

#check Crucial.witness_count
#print axioms Crucial.witness_count

#check Crucial.witness_least
#print axioms Crucial.witness_least

#check Crucial.witness_length
#print axioms Crucial.witness_length

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Crucial.Words", "Crucial.Orientation", "Crucial.Projection", "Crucial.Witness", "Crucial.Finite", "Crucial.Sharp", "Crucial"]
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
