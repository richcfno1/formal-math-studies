import Digits
import Columns
import Orders
import Carry
import AllTests
import ShortTests
import Boundary
import Schedule
import Trap
import Spacing
import Optimal
import Fiber
import Pairs
import Support
import Binary
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open PartialSums

#print PartialSums.digit
#print PartialSums.Allowed
#print PartialSums.read
#print PartialSums.Rows
#print PartialSums.Clear
#print PartialSums.Survives
#print PartialSums.Test
#print PartialSums.Short
#print PartialSums.Universal
#print PartialSums.Schedule
#print PartialSums.Detects
#print PartialSums.admissible
#print PartialSums.coefficient
#print PartialSums.Flat
#print PartialSums.Indexed
#print PartialSums.Conjecture
#print PartialSums.M
#check PartialSums.stripping
#check PartialSums.criterion
#check PartialSums.all_iff
#check PartialSums.small_iff
#check PartialSums.sharp_size
#check PartialSums.threshold
#check PartialSums.schedule_iff
#check PartialSums.optimal
#check PartialSums.binaryBudget
#check PartialSums.collected
#check PartialSums.parameterClassification
#check PartialSums.support_iff
#check PartialSums.journalSet
#check PartialSums.originalTerms
#check PartialSums.indexed_iff
#check PartialSums.singleEntry
#check PartialSums.dilcherEricksen
#print axioms PartialSums.atZero
#print axioms PartialSums.units
#print axioms PartialSums.tail
#print axioms PartialSums.low
#print axioms PartialSums.validLow
#print axioms PartialSums.monotoneBase
#print axioms PartialSums.shift
#print axioms PartialSums.read_zero
#print axioms PartialSums.read_self
#print axioms PartialSums.readStep
#print axioms PartialSums.readSmall
#print axioms PartialSums.readMul
#print axioms PartialSums.read_inj
#print axioms PartialSums.Rows.sub
#print axioms PartialSums.Rows.shrink
#print axioms PartialSums.Clear.sub
#print axioms PartialSums.parts
#print axioms PartialSums.clearStep
#print axioms PartialSums.smaller
#print axioms PartialSums.columnEq
#print axioms PartialSums.totalOK
#print axioms PartialSums.increasing
#print axioms PartialSums.block
#print axioms PartialSums.desc
#print axioms PartialSums.factorialRatio
#print axioms PartialSums.stripping
#print axioms PartialSums.mult_zero
#print axioms PartialSums.reduce
#print axioms PartialSums.zeroTotal
#print axioms PartialSums.carry
#print axioms PartialSums.criterion
#print axioms PartialSums.Test.sub
#print axioms PartialSums.Test.rows
#print axioms PartialSums.Clear.passes
#print axioms PartialSums.addOne
#print axioms PartialSums.passed
#print axioms PartialSums.all_iff
#print axioms PartialSums.sparse
#print axioms PartialSums.small_iff
#print axioms PartialSums.sharp_size
#print axioms PartialSums.radix_ok
#print axioms PartialSums.testTwo
#print axioms PartialSums.hidden
#print axioms PartialSums.threshold
#print axioms PartialSums.singletonClear
#print axioms PartialSums.extendStep
#print axioms PartialSums.sufficesSchedule
#print axioms PartialSums.trapRow
#print axioms PartialSums.trapSmall
#print axioms PartialSums.trapBig
#print axioms PartialSums.trapFails
#print axioms PartialSums.needLast
#print axioms PartialSums.needSpacing
#print axioms PartialSums.schedule_iff
#print axioms PartialSums.Schedule.bound
#print axioms PartialSums.design
#print axioms PartialSums.optimal
#print axioms PartialSums.binaryBudget
#print axioms PartialSums.bounded
#print axioms PartialSums.collected
#print axioms PartialSums.readUnique
#print axioms PartialSums.pair_sum
#print axioms PartialSums.pair_clear
#print axioms PartialSums.pair_rows
#print axioms PartialSums.twinFails
#print axioms PartialSums.squareClear
#print axioms PartialSums.weights
#print axioms PartialSums.goodParameters
#print axioms PartialSums.hiddenSurvivor
#print axioms PartialSums.parameterClassification
#print axioms PartialSums.onesFail
#print axioms PartialSums.binaryTrick
#print axioms PartialSums.binaryFails
#print axioms PartialSums.flat_iff
#print axioms PartialSums.support_iff
#print axioms PartialSums.journalSet
#print axioms PartialSums.residue
#print axioms PartialSums.corrected
#print axioms PartialSums.originalTerms
#print axioms PartialSums.binaryIndexed
#print axioms PartialSums.indexed_iff
#print axioms PartialSums.singleEntry
#print axioms PartialSums.dilcherEricksen

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Digits", "Columns", "Orders", "Carry", "AllTests", "ShortTests", "Boundary", "Schedule", "Trap", "Spacing", "Optimal", "Fiber", "Pairs", "Support", "Binary", "Journal"]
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
