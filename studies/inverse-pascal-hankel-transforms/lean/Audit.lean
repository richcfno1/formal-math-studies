import Common
import Convolution
import Jacobi
import Riordan
import Tridiagonal
import Reciprocal
import Orthogonal
import Tail
import Diagonal
import Factors
import Gram
import Rational
import Transforms
import Both
import Original
import Conjugate
import Companion
import Journal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Fractions
open InvPascal

#print InvPascal.H
#print InvPascal.hankel
#print InvPascal.arr
#print InvPascal.T
#print InvPascal.S
#print InvPascal.bin
#print InvPascal.A
#print InvPascal.Y
#print InvPascal.diag
#print InvPascal.total
#print InvPascal.original
#print InvPascal.conjugated
#print InvPascal.displayed
#print InvPascal.num
#print InvPascal.den
#print InvPascal.out
#print InvPascal.value
#print InvPascal.other
#print InvPascal.prediction
#print InvPascal.alt
#print InvPascal.direct
#print InvPascal.periodic
#print InvPascal.twist
#check InvPascal.multiply
#check InvPascal.Tleft
#check InvPascal.Tright
#check InvPascal.conjugate
#check InvPascal.yLeft
#check InvPascal.yConjugate
#check InvPascal.primarySeries
#check InvPascal.conjugateSeries
#check InvPascal.conjecture
#check InvPascal.parameter
#check InvPascal.companionConjecture
#check InvPascal.actualConjecture
#check InvPascal.discrepancy
#check InvPascal.exampleOne
#print axioms InvPascal.prodCoef
#print axioms InvPascal.zeroCol
#print axioms InvPascal.blockStep
#print axioms InvPascal.crossCol
#print axioms InvPascal.crossRow
#print axioms InvPascal.step
#print axioms InvPascal.interior
#print axioms InvPascal.detLower
#print axioms InvPascal.trimmed
#print axioms InvPascal.congruence
#print axioms InvPascal.reciprocal
#print axioms InvPascal.start
#print axioms InvPascal.colstep
#print axioms InvPascal.colinc
#print axioms InvPascal.colHigh
#print axioms InvPascal.colDiag
#print axioms InvPascal.mono
#print axioms InvPascal.scale
#print axioms InvPascal.bound
#print axioms InvPascal.lead
#print axioms InvPascal.pair
#print axioms InvPascal.ortho
#print axioms InvPascal.gramDet
#print axioms InvPascal.wt
#print axioms InvPascal.xpair
#print axioms InvPascal.skipDet
#print axioms InvPascal.expand
#print axioms InvPascal.recur
#print axioms InvPascal.diffForm
#print axioms InvPascal.firstDet
#print axioms InvPascal.shiftBound
#print axioms InvPascal.shiftLead
#print axioms InvPascal.shiftForm
#print axioms InvPascal.lone
#print axioms InvPascal.border
#print axioms InvPascal.secondDet
#print axioms InvPascal.factorRec
#print axioms InvPascal.factorJump
#print axioms InvPascal.connection
#print axioms InvPascal.factorClosed
#print axioms InvPascal.plainClosed
#print axioms InvPascal.rat
#print axioms InvPascal.rational
#print axioms InvPascal.twice
#print axioms InvPascal.firstPower
#print axioms InvPascal.secondPower
#print axioms InvPascal.basicCoeff
#print axioms InvPascal.main_det
#print axioms InvPascal.companion
#print axioms InvPascal.tailEq
#print axioms InvPascal.selfJac
#print axioms InvPascal.mainJac
#print axioms InvPascal.auxJac
#print axioms InvPascal.compX
#print axioms InvPascal.compC
#print axioms InvPascal.truncEq
#print axioms InvPascal.vanish
#print axioms InvPascal.interp
#print axioms InvPascal.multiply
#print axioms InvPascal.ident
#print axioms InvPascal.dvdOne
#print axioms InvPascal.leftOne
#print axioms InvPascal.inverseUnique
#print axioms InvPascal.diagonalSeries
#print axioms InvPascal.diagEntry
#print axioms InvPascal.k0
#print axioms InvPascal.h0
#print axioms InvPascal.kEq
#print axioms InvPascal.hEq
#print axioms InvPascal.Tleft
#print axioms InvPascal.Tright
#print axioms InvPascal.diagOriginal
#print axioms InvPascal.primary
#print axioms InvPascal.binEq
#print axioms InvPascal.compInv
#print axioms InvPascal.binShift
#print axioms InvPascal.conjugate
#print axioms InvPascal.kZero
#print axioms InvPascal.jEq
#print axioms InvPascal.kMul
#print axioms InvPascal.kQuadratic
#print axioms InvPascal.yLeft
#print axioms InvPascal.yConjugate
#print axioms InvPascal.ySeries
#print axioms InvPascal.total_arr
#print axioms InvPascal.source
#print axioms InvPascal.actual
#print axioms InvPascal.parameter
#print axioms InvPascal.conjecture
#print axioms InvPascal.shiftedConjecture
#print axioms InvPascal.adjust
#print axioms InvPascal.companionConjecture
#print axioms InvPascal.actualConjecture
#print axioms InvPascal.discrepancy
#print axioms InvPascal.exampleOne
#print axioms InvPascal.cancelOne
#print axioms InvPascal.alternating
#print axioms InvPascal.altUnique
#print axioms InvPascal.periodicEq
#print axioms InvPascal.perUnique
#print axioms InvPascal.primarySeries
#print axioms InvPascal.conjugateSeries

#check InvPascal.shiftedConjecture

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Common", "Convolution", "Jacobi", "Riordan", "Tridiagonal", "Reciprocal", "Orthogonal", "Tail", "Diagonal", "Factors", "Gram", "Rational", "Transforms", "Both", "Original", "Conjugate", "Companion", "Journal", "Fractions"]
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
