import Base
import Step
import Bits
import Transfer
import Table
import Recurrence
import Roots
import FilterSequence
import Bound
import Window
import Early
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open GraphBell

#print GraphBell.edge
#print GraphBell.Stable
#print GraphBell.Leader
#print GraphBell.bell
#print GraphBell.Quasigeometric
#print GraphBell.Conjecture41
#print GraphBell.Slot
#print GraphBell.bit
#print GraphBell.T
#print GraphBell.a
#print GraphBell.P
#print GraphBell.rate
#print GraphBell.F
#print GraphBell.delta
#print GraphBell.Fit
#print GraphBell.defect
#check GraphBell.distance
#check GraphBell.tailEquiv
#check GraphBell.encoding
#check GraphBell.addVertex
#check GraphBell.slots
#check GraphBell.transfer
#check GraphBell.actual
#check GraphBell.recurrence
#check GraphBell.negative
#check GraphBell.positiveRoot
#check GraphBell.exactFilter
#check GraphBell.mass
#check GraphBell.resolution
#check GraphBell.witness
#check GraphBell.later
#check GraphBell.never
#check GraphBell.everyNine
#check GraphBell.kThree
#check GraphBell.duncanPeele
#print axioms GraphBell.distance
#print axioms GraphBell.memBlock
#print axioms GraphBell.self
#print axioms GraphBell.related
#print axioms GraphBell.common
#print axioms GraphBell.tailEquiv
#print axioms GraphBell.putSucc
#print axioms GraphBell.putZero
#print axioms GraphBell.nonzero
#print axioms GraphBell.prevEq
#print axioms GraphBell.omitPut
#print axioms GraphBell.recover
#print axioms GraphBell.firstInj
#print axioms GraphBell.oneToOne
#print axioms GraphBell.isOn
#print axioms GraphBell.nextBit
#print axioms GraphBell.leftOn
#print axioms GraphBell.leftOff
#print axioms GraphBell.slots
#print axioms GraphBell.three
#print axioms GraphBell.childSum
#print axioms GraphBell.transfer
#print axioms GraphBell.actual
#print axioms GraphBell.start
#print axioms GraphBell.T0
#print axioms GraphBell.T1
#print axioms GraphBell.T2
#print axioms GraphBell.T3
#print axioms GraphBell.T4
#print axioms GraphBell.T5
#print axioms GraphBell.T6
#print axioms GraphBell.T7
#print axioms GraphBell.balance
#print axioms GraphBell.shift0
#print axioms GraphBell.shift1
#print axioms GraphBell.shift2
#print axioms GraphBell.shift3
#print axioms GraphBell.shift4
#print axioms GraphBell.shift5
#print axioms GraphBell.shift6
#print axioms GraphBell.shift7
#print axioms GraphBell.shift8
#print axioms GraphBell.recurrence
#print axioms GraphBell.init0
#print axioms GraphBell.init1
#print axioms GraphBell.init2
#print axioms GraphBell.init3
#print axioms GraphBell.init4
#print axioms GraphBell.init5
#print axioms GraphBell.init6
#print axioms GraphBell.init7
#print axioms GraphBell.init8
#print axioms GraphBell.polyCont
#print axioms GraphBell.negative
#print axioms GraphBell.positiveRoot
#print axioms GraphBell.separated
#print axioms GraphBell.stepFilter
#print axioms GraphBell.initialFilter
#print axioms GraphBell.exactFilter
#print axioms GraphBell.largeInitial
#print axioms GraphBell.grows
#print axioms GraphBell.up
#print axioms GraphBell.mass
#print axioms GraphBell.filterBound
#print axioms GraphBell.commute
#print axioms GraphBell.response
#print axioms GraphBell.near
#print axioms GraphBell.resolution
#print axioms GraphBell.witness
#print axioms GraphBell.later
#print axioms GraphBell.val9
#print axioms GraphBell.val10
#print axioms GraphBell.val11
#print axioms GraphBell.val12
#print axioms GraphBell.val13
#print axioms GraphBell.val14
#print axioms GraphBell.val15
#print axioms GraphBell.val16
#print axioms GraphBell.val17
#print axioms GraphBell.val18
#print axioms GraphBell.val19
#print axioms GraphBell.val20
#print axioms GraphBell.val21
#print axioms GraphBell.val22
#print axioms GraphBell.val23
#print axioms GraphBell.val24
#print axioms GraphBell.val25
#print axioms GraphBell.val26
#print axioms GraphBell.val27
#print axioms GraphBell.val28
#print axioms GraphBell.val29
#print axioms GraphBell.val30
#print axioms GraphBell.val31
#print axioms GraphBell.val32
#print axioms GraphBell.val33
#print axioms GraphBell.val34
#print axioms GraphBell.val35
#print axioms GraphBell.val36
#print axioms GraphBell.val37
#print axioms GraphBell.val38
#print axioms GraphBell.val39
#print axioms GraphBell.val40
#print axioms GraphBell.val41
#print axioms GraphBell.val42
#print axioms GraphBell.val43
#print axioms GraphBell.val44
#print axioms GraphBell.val45
#print axioms GraphBell.val46
#print axioms GraphBell.val47
#print axioms GraphBell.val48
#print axioms GraphBell.val49
#print axioms GraphBell.val50
#print axioms GraphBell.box
#print axioms GraphBell.localFail
#print axioms GraphBell.gap6
#print axioms GraphBell.gap13
#print axioms GraphBell.gap20
#print axioms GraphBell.gap27
#print axioms GraphBell.gap34
#print axioms GraphBell.gap41
#print axioms GraphBell.gap48
#print axioms GraphBell.never
#print axioms GraphBell.everyNine
#print axioms GraphBell.kThree
#print axioms GraphBell.duncanPeele

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Base", "Step", "Bits", "Transfer", "Table", "Recurrence", "Roots", "FilterSequence", "Bound", "Window", "Early", "Journal"]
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
