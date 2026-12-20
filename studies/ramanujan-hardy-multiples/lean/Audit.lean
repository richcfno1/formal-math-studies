import Basis
import Blocks
import Period
import Complement
import Words
import Copies
import Seed
import Layers
import Product
import Tuning
import Multiplicative
import Choose
import Carry
import Additive
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open DigitsRH

#print DigitsRH.S
#print DigitsRH.R
#print DigitsRH.ARH
#print DigitsRH.MRH
#print DigitsRH.Niven
#print DigitsRH.Block
#print DigitsRH.Has
#print DigitsRH.Valid
#print DigitsRH.contains
#check DigitsRH.Has.word
#check DigitsRH.multiplicative
#check DigitsRH.tuned
#check DigitsRH.wrap_props
#check DigitsRH.repeatARH
#check DigitsRH.additive
#check DigitsRH.prescribed
#check DigitsRH.questionOne
#check DigitsRH.allIntegers
#print axioms DigitsRH.Valid.app
#print axioms DigitsRH.Valid.rev
#print axioms DigitsRH.padded
#print axioms DigitsRH.pad_value
#print axioms DigitsRH.pad_digits
#print axioms DigitsRH.S_split
#print axioms DigitsRH.S_shift
#print axioms DigitsRH.R_shift
#print axioms DigitsRH.S_mod
#print axioms DigitsRH.Block.rev
#print axioms DigitsRH.Block.lt
#print axioms DigitsRH.Block.sum
#print axioms DigitsRH.Block.unique
#print axioms DigitsRH.Block.app
#print axioms DigitsRH.Block.zeros
#print axioms DigitsRH.Block.one
#print axioms DigitsRH.Block.exists_rev
#print axioms DigitsRH.Block.exact
#print axioms DigitsRH.width
#print axioms DigitsRH.Block.canonical
#print axioms DigitsRH.Segment.zero
#print axioms DigitsRH.join_lt
#print axioms DigitsRH.Segment.low
#print axioms DigitsRH.Segment.high
#print axioms DigitsRH.Segment.finish
#print axioms DigitsRH.Has.high
#print axioms DigitsRH.Has.shift
#print axioms DigitsRH.Has.word
#print axioms DigitsRH.collision
#print axioms DigitsRH.powers
#print axioms DigitsRH.period
#print axioms DigitsRH.complement
#print axioms DigitsRH.Block.comp
#print axioms DigitsRH.S_complement
#print axioms DigitsRH.full
#print axioms DigitsRH.Block.extend
#print axioms DigitsRH.unitSum
#print axioms DigitsRH.Block.unit
#print axioms DigitsRH.topDigits
#print axioms DigitsRH.seedBounds
#print axioms DigitsRH.seed
#print axioms DigitsRH.revFactor
#print axioms DigitsRH.expand
#print axioms DigitsRH.product_sum
#print axioms DigitsRH.product_has
#print axioms DigitsRH.selectWidth
#print axioms DigitsRH.multiplicative
#print axioms DigitsRH.initial
#print axioms DigitsRH.liftCore
#print axioms DigitsRH.layer
#print axioms DigitsRH.stack
#print axioms DigitsRH.assemble
#print axioms DigitsRH.tune
#print axioms DigitsRH.represent
#print axioms DigitsRH.sizes
#print axioms DigitsRH.periodFull
#print axioms DigitsRH.wrap_base
#print axioms DigitsRH.tuned
#print axioms DigitsRH.wrap_block
#print axioms DigitsRH.wrap_reverse
#print axioms DigitsRH.wrap_eq
#print axioms DigitsRH.wrap_props
#print axioms DigitsRH.copies_pos
#print axioms DigitsRH.copies_succ
#print axioms DigitsRH.copies_mul
#print axioms DigitsRH.copies_div
#print axioms DigitsRH.copies_sum
#print axioms DigitsRH.copies_reverse
#print axioms DigitsRH.repeatARH
#print axioms DigitsRH.additive
#print axioms DigitsRH.prescribed
#print axioms DigitsRH.questionOne
#print axioms DigitsRH.signed
#print axioms DigitsRH.allIntegers

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Blocks", "Period", "Complement", "Words", "Copies", "Seed", "Layers", "Product", "Tuning", "Multiplicative", "Choose", "Carry", "Additive", "Journal"]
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
