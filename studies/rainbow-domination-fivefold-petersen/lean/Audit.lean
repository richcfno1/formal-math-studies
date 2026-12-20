import Basis
import Capacity
import Columns
import Perfect
import Charge
import Slopes
import Construction
import Lower
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Rainbow.mass
#print Rainbow.covered
#print Rainbow.Period
#print Rainbow.Dominating
#print Rainbow.weight
#print Rainbow.Attains
#print Rainbow.Minimum
#print Rainbow.proposed
#print Rainbow.Sharpness
#print Rainbow.Twist
#print Rainbow.Legal
#check Rainbow.counterexample
#check Rainbow.infinite
#check Rainbow.classification
#check Rainbow.columns
#check Rainbow.balance
#check Rainbow.regularRun
#check Rainbow.triple
#check Rainbow.boundary
#check Rainbow.lower
#check Rainbow.construction
#check Rainbow.heavy
#check Rainbow.baseline
#check Rainbow.exactValue
#print axioms Rainbow.testIn
#print axioms Rainbow.testOut
#print axioms Rainbow.rot_total
#print axioms Rainbow.turn_cost
#print axioms Rainbow.five
#print axioms Rainbow.rev_rot
#print axioms Rainbow.rot_rev
#print axioms Rainbow.turn_ok
#print axioms Rainbow.panelTwist
#print axioms Rainbow.onGraph
#print axioms Rainbow.flat
#print axioms Rainbow.count
#print axioms Rainbow.columns
#print axioms Rainbow.massLe
#print axioms Rainbow.missLe
#print axioms Rainbow.unionLe
#print axioms Rainbow.rowLe
#print axioms Rainbow.upperCup
#print axioms Rainbow.reqBound
#print axioms Rainbow.insideBound
#print axioms Rainbow.demandBound
#print axioms Rainbow.outsideBound
#print axioms Rainbow.relation
#print axioms Rainbow.slide
#print axioms Rainbow.same
#print axioms Rainbow.zeroWindow
#print axioms Rainbow.straight
#print axioms Rainbow.chooseOrigin
#print axioms Rainbow.loss_eq
#print axioms Rainbow.balance
#print axioms Rainbow.budget
#print axioms Rainbow.pairBound
#print axioms Rainbow.beside
#print axioms Rainbow.regularRun
#print axioms Rainbow.sameTile
#print axioms Rainbow.idx_fin
#print axioms Rainbow.asTile
#print axioms Rainbow.rows_all
#print axioms Rainbow.library
#print axioms Rainbow.perfect
#print axioms Rainbow.turn_tile
#print axioms Rainbow.tile_cost
#print axioms Rainbow.triple
#print axioms Rainbow.sameIndex
#print axioms Rainbow.congrIdx
#print axioms Rainbow.slopes
#print axioms Rainbow.residue
#print axioms Rainbow.tileDiff
#print axioms Rainbow.both
#print axioms Rainbow.separated
#print axioms Rainbow.close
#print axioms Rainbow.validTile
#print axioms Rainbow.threeRegular
#print axioms Rainbow.normal
#print axioms Rainbow.onset
#print axioms Rainbow.follow
#print axioms Rainbow.boundary
#print axioms Rainbow.lower
#print axioms Rainbow.rollStep
#print axioms Rainbow.packTwist
#print axioms Rainbow.standard
#print axioms Rainbow.last
#print axioms Rainbow.reduceLegal
#print axioms Rainbow.packLegal
#print axioms Rainbow.construction
#print axioms Rainbow.light
#print axioms Rainbow.heavy
#print axioms Rainbow.baseline
#print axioms Rainbow.classification
#print axioms Rainbow.exactValue
#print axioms Rainbow.infinite
#print axioms Rainbow.counterexample

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Capacity", "Columns", "Perfect", "Charge", "Slopes", "Construction", "Lower", "Answer"]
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
