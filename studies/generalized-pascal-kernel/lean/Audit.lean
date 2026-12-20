import Rows
import Degrees
import Pascal
import Shift
import Riordan
import Value
import Frame
import Flag
import Kernel
import Journal
import Orders
import Singular
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Ranks
open Barry

#print Barry.G
#print Barry.F
#print Barry.entry
#print Barry.journalRow
#print Barry.numerator
#print Barry.matrixOf
#print Barry.source
#print Barry.D
#print Barry.L
#print Barry.P
#print Barry.Q
#print Barry.T
#print Barry.kernel
#print Barry.shifted
#check Barry.Ginv
#check Barry.riordan
#check Barry.journalRow_eq
#check Barry.equation
#check Barry.quotientUnique
#check Barry.universal
#check Barry.sourceEq
#check Barry.uniqueSource
#check Barry.conjecture31
#check Barry.rank31
#print axioms Barry.degreeL
#print axioms Barry.degreeXC
#print axioms Barry.degreeP
#print axioms Barry.degreeQ
#print axioms Barry.degreeT
#print axioms Barry.topP
#print axioms Barry.topQ
#print axioms Barry.Tsucc
#print axioms Barry.bandLast
#print axioms Barry.bandUp
#print axioms Barry.fixedMinor
#print axioms Barry.E_add
#print axioms Barry.E_scale
#print axioms Barry.E_X
#print axioms Barry.E_low
#print axioms Barry.E_sub
#print axioms Barry.E_step
#print axioms Barry.E_kill
#print axioms Barry.E_row
#print axioms Barry.frameUp
#print axioms Barry.frameDet
#print axioms Barry.bandShift
#print axioms Barry.applyBand
#print axioms Barry.factor
#print axioms Barry.detRight
#print axioms Barry.kernelSucc
#print axioms Barry.numeratorStep
#print axioms Barry.equation
#print axioms Barry.cancel
#print axioms Barry.quotientUnique
#print axioms Barry.leftDet
#print axioms Barry.kernelFactor
#print axioms Barry.universal
#print axioms Barry.rowStep
#print axioms Barry.first
#print axioms Barry.recurrence
#print axioms Barry.Ginv
#print axioms Barry.colZero
#print axioms Barry.colStep
#print axioms Barry.riordan
#print axioms Barry.coefficient
#print axioms Barry.journalRow_eq
#print axioms Barry.increment
#print axioms Barry.formula
#print axioms Barry.uniqueSource
#print axioms Barry.sourceEq
#print axioms Barry.sourceFactor
#print axioms Barry.conjecture31
#print axioms Barry.flagRank
#print axioms Barry.translateDet
#print axioms Barry.translateRow
#print axioms Barry.sameRank
#print axioms Barry.shiftEntry
#print axioms Barry.shiftL
#print axioms Barry.Wstep
#print axioms Barry.pair
#print axioms Barry.entryOrder
#print axioms Barry.zeroBlock
#print axioms Barry.pivot
#print axioms Barry.zeroRank
#print axioms Barry.doubleRank
#print axioms Barry.powers
#print axioms Barry.shiftedPower
#print axioms Barry.collapse
#print axioms Barry.rank31

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Rows", "Degrees", "Pascal", "Shift", "Riordan", "Value", "Frame", "Flag", "Kernel", "Journal", "Orders", "Singular", "Ranks"]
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
