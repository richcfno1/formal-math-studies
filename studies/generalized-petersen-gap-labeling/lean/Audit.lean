import Petersen
import Extend
import Parity
import Templates
import Words
import Arithmetic
import Forbidden
import Small
import Step
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print GP.gap
#print GP.outer
#print GP.inner
#print GP.Local
#print GP.Proper
#print GP.Cyclic
#print GP.Admits
#print GP.Optimum
#print GP.predicted
#print GP.Conjecture41
#print GP.Mode
#check GP.solution
#check GP.equivalent
#check GP.binary
#check GP.bipartite
#check GP.large
#check GP.template
#check GP.phase
#check GP.extend
#check GP.stepTwo
#check GP.reflected
#check GP.small
#check GP.forbidThree
#check GP.forbidSix
#check GP.classification
#print axioms GP.shifted
#print axioms GP.equivalent
#print axioms GP.shiftMul
#print axioms GP.reduced
#print axioms GP.data
#print axioms GP.alternating
#print axioms GP.binary
#print axioms GP.bipartite
#print axioms GP.norm
#print axioms GP.template
#print axioms GP.routed
#print axioms GP.routeBack
#print axioms GP.gapZero
#print axioms GP.onOuter
#print axioms GP.onInner
#print axioms GP.phase
#print axioms GP.criterion
#print axioms GP.chooseStep
#print axioms GP.smallStep
#print axioms GP.nearHalf
#print axioms GP.middle10
#print axioms GP.middle11
#print axioms GP.middle00
#print axioms GP.large
#print axioms GP.reducedLocal
#print axioms GP.period4
#print axioms GP.renew
#print axioms GP.interval
#print axioms GP.extend
#print axioms GP.readCyclic
#print axioms GP.testSound
#print axioms GP.witness
#print axioms GP.sixSound
#print axioms GP.seed
#print axioms GP.tiny
#print axioms GP.other
#print axioms GP.base15
#print axioms GP.base16
#print axioms GP.base17
#print axioms GP.base18
#print axioms GP.blocks
#print axioms GP.stepTwo
#print axioms GP.reflected
#print axioms GP.spareWords
#print axioms GP.allSmall
#print axioms GP.small
#print axioms GP.selectedMem
#print axioms GP.noThree
#print axioms GP.noSix
#print axioms GP.forbidThree
#print axioms GP.forbidSix
#print axioms GP.raiseLimit
#print axioms GP.four
#print axioms GP.ternary
#print axioms GP.classification
#print axioms GP.solution

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Petersen", "Extend", "Parity", "Templates", "Words", "Arithmetic", "Forbidden", "Small", "Step", "Answer"]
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
