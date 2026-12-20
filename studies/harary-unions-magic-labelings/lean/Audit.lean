import Basis
import Labels
import Plan
import Generator
import Tables
import Permutations
import Counting
import Answer
import Harary
import Lift
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Complete

#print Magic.star
#print Magic.incident
#print Magic.value
#print Magic.Total
#print Magic.ESuper
#print Magic.VSuper
#print Magic.Conjecture2
#print Magic.OddCopies
#print Magic.Plan
#print Magic.Registered
#print Magic.Pairs
#print Magic.Harary.prev
#print Magic.Harary.diag
#print Magic.Harary.total
#print Magic.Harary.EdgeFirst
#print Magic.Harary.Conjecture1
#check Magic.Harary.resolved
#check Magic.Harary.allOdd
#check Magic.solution
#check Magic.completeOdd
#check Magic.noRepeats
#check Magic.endpoints
#check Magic.simple
#check Magic.completeCopies
#check Magic.both
#check Magic.generate
#check Magic.many
#check Magic.countOdd
#check Magic.countEven
#check Magic.classification
#print axioms Magic.noRepeats
#print axioms Magic.endpoints
#print axioms Magic.completeCopies
#print axioms Magic.simple
#print axioms Magic.rank_range
#print axioms Magic.rank_shift
#print axioms Magic.rank_reflect
#print axioms Magic.join
#print axioms Magic.registered
#print axioms Magic.labels
#print axioms Magic.longBefore
#print axioms Magic.shortBefore
#print axioms Magic.disjoint
#print axioms Magic.planRank
#print axioms Magic.put_injective
#print axioms Magic.reorder_injective
#print axioms Magic.fillRank
#print axioms Magic.scaled
#print axioms Magic.fixed
#print axioms Magic.sumProof
#print axioms Magic.generate
#print axioms Magic.even
#print axioms Magic.odd
#print axioms Magic.both
#print axioms Magic.solution
#print axioms Magic.completeOdd
#print axioms Magic.move_long
#print axioms Magic.move_short
#print axioms Magic.move_inj
#print axioms Magic.varyRank
#print axioms Magic.shiftRank
#print axioms Magic.distinct
#print axioms Magic.cancel
#print axioms Magic.valid
#print axioms Magic.many
#print axioms Magic.countEven
#print axioms Magic.countOdd
#print axioms Magic.splitFour
#print axioms Magic.lone
#print axioms Magic.impossible
#print axioms Magic.classification
#print axioms Magic.Harary.residueEq
#print axioms Magic.Harary.rowResidue
#print axioms Magic.Harary.ring_inj
#print axioms Magic.Harary.chord_inj
#print axioms Magic.Harary.vertex_inj
#print axioms Magic.Harary.disjoint
#print axioms Magic.Harary.expand
#print axioms Magic.Harary.ev
#print axioms Magic.Harary.ee
#print axioms Magic.Harary.projection
#print axioms Magic.Harary.complementary
#print axioms Magic.Harary.edge_sum
#print axioms Magic.Harary.transferred
#print axioms Magic.Harary.source
#print axioms Magic.Harary.allOdd
#print axioms Magic.Harary.resolved

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Labels", "Plan", "Generator", "Tables", "Permutations", "Counting", "Answer", "Harary", "Lift", "Complete"]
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
