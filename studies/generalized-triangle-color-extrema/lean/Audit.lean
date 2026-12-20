import Model
import Pairs
import Expansion
import Rows
import Five
import Six
import LocalSections
import Stability
import Rigidity
import Average
import Shapes
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Extremal

#print ColoredF5.Family
#print ColoredF5.triples
#print ColoredF5.distinct
#print ColoredF5.Valid
#print ColoredF5.total
#print ColoredF5.partitionBound
#print ColoredF5.claim
#print ColoredF5.Conjecture23
#print ColoredF5.star
#print ColoredF5.legal
#print ColoredF5.Good
#print ColoredF5.bit
#print ColoredF5.pair
#print ColoredF5.mass
#print ColoredF5.Repeat
#print ColoredF5.doubled
#print ColoredF5.plain
#print ColoredF5.repetitions
#print ColoredF5.full
#print ColoredF5.common
#print ColoredF5.mono
#print ColoredF5.cap
#print ColoredF5.shape
#check ColoredF5.counterexample
#check ColoredF5.violates
#check ColoredF5.sharp
#check ColoredF5.binary
#check ColoredF5.equality
#check ColoredF5.Valid.upper
#check ColoredF5.Valid.strict
#check ColoredF5.Valid.gap
#check ColoredF5.attainable
#check ColoredF5.Valid.good
#check ColoredF5.Valid.small
#check ColoredF5.Valid.two
#check ColoredF5.Good.stability
#print axioms ColoredF5.star_valid
#print axioms ColoredF5.card_star
#print axioms ColoredF5.star_size
#print axioms ColoredF5.violates
#print axioms ColoredF5.counterexample
#print axioms ColoredF5.pair_bound
#print axioms ColoredF5.Valid.good
#print axioms ColoredF5.bit_mass
#print axioms ColoredF5.Valid.pair_mass
#print axioms ColoredF5.Good.light
#print axioms ColoredF5.erase_triples
#print axioms ColoredF5.Good.doubled_of_erase
#print axioms ColoredF5.addVertex
#print axioms ColoredF5.one_sum
#print axioms ColoredF5.singleton_one
#print axioms ColoredF5.mass4
#print axioms ColoredF5.mass5
#print axioms ColoredF5.mass6
#print axioms ColoredF5.avoid_left
#print axioms ColoredF5.avoid_right
#print axioms ColoredF5.legal_sum
#print axioms ColoredF5.legal_pair
#print axioms ColoredF5.five_rows
#print axioms ColoredF5.six_row
#print axioms ColoredF5.six_positive
#print axioms ColoredF5.Good.fixed5
#print axioms ColoredF5.Good.fixed6
#print axioms ColoredF5.Good.on5
#print axioms ColoredF5.Good.on6
#print axioms ColoredF5.sections
#print axioms ColoredF5.unit_mass
#print axioms ColoredF5.choose_sections
#print axioms ColoredF5.twice_le
#print axioms ColoredF5.none_iff
#print axioms ColoredF5.survives
#print axioms ColoredF5.Good.on7
#print axioms ColoredF5.Good.stability
#print axioms ColoredF5.Good.large
#print axioms ColoredF5.plain.covers
#print axioms ColoredF5.Valid.exchange
#print axioms ColoredF5.Valid.filled
#print axioms ColoredF5.Valid.one_color
#print axioms ColoredF5.doubled.both
#print axioms ColoredF5.off_left
#print axioms ColoredF5.off_right
#print axioms ColoredF5.off_const
#print axioms ColoredF5.off_pair
#print axioms ColoredF5.average
#print axioms ColoredF5.same_size
#print axioms ColoredF5.Valid.strict
#print axioms ColoredF5.full_valid
#print axioms ColoredF5.mono_valid
#print axioms ColoredF5.full.size
#print axioms ColoredF5.common.size
#print axioms ColoredF5.mono.size
#print axioms ColoredF5.Valid.all
#print axioms ColoredF5.mono_of_two
#print axioms ColoredF5.Valid.small
#print axioms ColoredF5.Valid.two
#print axioms ColoredF5.Valid.upper
#print axioms ColoredF5.shape.size
#print axioms ColoredF5.equality
#print axioms ColoredF5.attainable
#print axioms ColoredF5.sharp
#print axioms ColoredF5.binary
#print axioms ColoredF5.Valid.gap

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Model", "Pairs", "Expansion", "Rows", "Five", "Six", "LocalSections", "Stability", "Rigidity", "Average", "Shapes", "Extremal"]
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
