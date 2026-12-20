import Common
import Blocks
import Moments
import Square
import Chebyshev
import Grid
import Bases
import Jets
import Series
import Reduction
import Five
import Laplace
import Residues
import Closed
import Generating
import Split
import Gap
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Jacob

#print Jacob.divisor
#print Jacob.series
#print Jacob.M
#print Jacob.Hankel
#print Jacob.H
#print Jacob.printed
#print Jacob.denominator
#print Jacob.claimed
#print Jacob.conjecture
#print Jacob.numerator
#print Jacob.quotient
#print Jacob.unit3
#print Jacob.f1
#print Jacob.f2
#print Jacob.f3
#print Jacob.answer
#print Jacob.closed
#print Jacob.gap
#print Jacob.gapPoly
#check Jacob.uniqueSeries
#check Jacob.reduction
#check Jacob.allOrders
#check Jacob.firstSplit
#check Jacob.secondSplit
#check Jacob.thirdSplit
#check Jacob.threeSections
#check Jacob.corrected
#check Jacob.test11
#check Jacob.refutation
#check Jacob.gapFormula
#check Jacob.errors
#print axioms Jacob.pad_nonneg
#print axioms Jacob.pad_neg
#print axioms Jacob.pascal
#print axioms Jacob.pasDen
#print axioms Jacob.maskedDen
#print axioms Jacob.horizontal
#print axioms Jacob.vertical
#print axioms Jacob.diagonal
#print axioms Jacob.represents
#print axioms Jacob.unique
#print axioms Jacob.projection
#print axioms Jacob.offset
#print axioms Jacob.offsetCoeff
#print axioms Jacob.readCoeff
#print axioms Jacob.oneCoeff
#print axioms Jacob.equivalence
#print axioms Jacob.actualSeries
#print axioms Jacob.mono
#print axioms Jacob.advance
#print axioms Jacob.mirror
#print axioms Jacob.next
#print axioms Jacob.block
#print axioms Jacob.lm
#print axioms Jacob.nm
#print axioms Jacob.cscale
#print axioms Jacob.wmul
#print axioms Jacob.lamW
#print axioms Jacob.nuW
#print axioms Jacob.bound
#print axioms Jacob.top
#print axioms Jacob.tail_apply
#print axioms Jacob.ortho
#print axioms Jacob.diagonalTail
#print axioms Jacob.highTail
#print axioms Jacob.nuShift
#print axioms Jacob.nuRec
#print axioms Jacob.cut
#print axioms Jacob.rotates
#print axioms Jacob.turn
#print axioms Jacob.lowerFive
#print axioms Jacob.columns
#print axioms Jacob.chebDet
#print axioms Jacob.atHigh
#print axioms Jacob.basic
#print axioms Jacob.basisDet
#print axioms Jacob.jets
#print axioms Jacob.smallDet
#print axioms Jacob.diffDet
#print axioms Jacob.inside
#print axioms Jacob.rawDet
#print axioms Jacob.reduction
#print axioms Jacob.Pzero
#print axioms Jacob.Pone
#print axioms Jacob.Ptwo
#print axioms Jacob.vstep
#print axioms Jacob.ustep
#print axioms Jacob.Pthree
#print axioms Jacob.Pfour
#print axioms Jacob.weightOne
#print axioms Jacob.reduceMod
#print axioms Jacob.evalFive
#print axioms Jacob.d3eq
#print axioms Jacob.d4eq
#print axioms Jacob.d5eq
#print axioms Jacob.det0
#print axioms Jacob.det1
#print axioms Jacob.det2
#print axioms Jacob.small
#print axioms Jacob.hankelClosed
#print axioms Jacob.fourth
#print axioms Jacob.shiftAnswer
#print axioms Jacob.recurrence
#print axioms Jacob.clear
#print axioms Jacob.expanded
#print axioms Jacob.large
#print axioms Jacob.early
#print axioms Jacob.gf
#print axioms Jacob.extract
#print axioms Jacob.mismatch
#print axioms Jacob.eleven
#print axioms Jacob.firstSplit
#print axioms Jacob.secondSplit
#print axioms Jacob.auxSplit
#print axioms Jacob.byUnit
#print axioms Jacob.thirdSplit
#print axioms Jacob.splitIdentity
#print axioms Jacob.fourthGap
#print axioms Jacob.shiftGap
#print axioms Jacob.gapRecurrence
#print axioms Jacob.expandedGap
#print axioms Jacob.largeGap
#print axioms Jacob.earlyGap
#print axioms Jacob.gfGap
#print axioms Jacob.gapFormula
#print axioms Jacob.whenGap
#print axioms Jacob.uniqueSeries
#print axioms Jacob.allOrders
#print axioms Jacob.threeSections
#print axioms Jacob.corrected
#print axioms Jacob.test11
#print axioms Jacob.refutation
#print axioms Jacob.errors

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Common", "Blocks", "Moments", "Square", "Chebyshev", "Grid", "Bases", "Jets", "Series", "Reduction", "Five", "Laplace", "Residues", "Closed", "Generating", "Split", "Gap", "Journal"]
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
