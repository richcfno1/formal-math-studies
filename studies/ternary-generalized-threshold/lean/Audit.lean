import Ternary.Fork
import Ternary.Windows
import Ternary.Powers
import Ternary.Rows
import Ternary.Collision
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Ternary

#print Ternary.Word
#print Ternary.factor
#print Ternary.Repetition
#print Ternary.Free
#print Ternary.FreePlus
#print Ternary.ThresholdAt
#print Ternary.Conjecture2
#check Ternary.journal
#check Ternary.stronger
#check Ternary.failure
#check Ternary.refutation
#print axioms Ternary.repeatIndex
#print axioms Ternary.Fork.cover
#print axioms Ternary.Fork.common
#print axioms Ternary.Fork.forced
#print axioms Ternary.deterministic
#print axioms Ternary.deterministicMatch
#print axioms Ternary.edgeExclusion
#print axioms Ternary.tripleExclusion
#print axioms Ternary.row
#print axioms Ternary.noSafe
#print axioms Ternary.collision
#print axioms Ternary.asRepetition
#print axioms Ternary.necessary
#print axioms Ternary.journal
#print axioms Ternary.stronger
#print axioms Ternary.failure
#print axioms Ternary.refutation

#check Ternary.Fork.Separate.symm
#print axioms Ternary.Fork.Separate.symm

#check Ternary.Fork.eq_of_code
#print axioms Ternary.Fork.eq_of_code

#check Ternary.Fork.nd
#print axioms Ternary.Fork.nd

#check Ternary.copies
#print axioms Ternary.copies

#check Ternary.length_factor
#print axioms Ternary.length_factor

#check Ternary.offsets
#print axioms Ternary.offsets

#check Ternary.pack_lt
#print axioms Ternary.pack_lt

#check Ternary.pref
#print axioms Ternary.pref

#check Ternary.slot_le
#print axioms Ternary.slot_le

#check Ternary.spacing
#print axioms Ternary.spacing

#check Ternary.split
#print axioms Ternary.split

#check Ternary.unpack
#print axioms Ternary.unpack

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Ternary.Fork", "Ternary.Windows", "Ternary.Powers", "Ternary.Rows", "Ternary.Collision", "Ternary"]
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
