import Products.Chains
import Products.Decode
import Products.Finite
import Products.Data
import Products.LargeSync
import Products.LargeTables
import Products.SmallSync
import Products.SmallTables
import Products.Source
import Products.Target
import Products.Words
import Products.Prune
import Products.Upper
import Products.Tree
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Products

#print Products.segment
#print Products.product
#print Products.read
#print Products.Period
#print Products.Admissible
#print Products.Exact
#print Products.source
#print Products.target
#check Products.journal
#check Products.simultaneous
#print axioms Products.Chain.phase
#print axioms Products.Chain.aligned
#print axioms Products.Chain.decode
#print axioms Products.Finite.syncOfCheck
#print axioms Products.Finite.excluded
#print axioms Products.Data.smallValid
#print axioms Products.Data.largeValid
#print axioms Products.edgesOK
#print axioms Products.coverSmall
#print axioms Products.coverLarge
#print axioms Products.sourceBound
#print axioms Products.locate
#print axioms Products.targetBound
#print axioms Products.window
#print axioms Products.toChain
#print axioms Products.upper
#print axioms Products.Prune.sound
#print axioms Products.Prune.two
#print axioms Products.prepend
#print axioms Products.buildLower
#print axioms Products.lower
#print axioms Products.journal
#print axioms Products.simultaneous

#check Products.Data.largeSyn
#print axioms Products.Data.largeSyn

#check Products.Data.smallSyn
#print axioms Products.Data.smallSyn

#check Products.Finite.congr
#print axioms Products.Finite.congr

#check Products.Finite.extract
#print axioms Products.Finite.extract

#check Products.after
#print axioms Products.after

#check Products.base
#print axioms Products.base

#check Products.byEight
#print axioms Products.byEight

#check Products.fixed
#print axioms Products.fixed

#check Products.image_at
#print axioms Products.image_at

#check Products.inside
#print axioms Products.inside

#check Products.ofPairs
#print axioms Products.ofPairs

#check Products.prodcons
#print axioms Products.prodcons

#check Products.prodlen
#print axioms Products.prodlen

#check Products.seglen
#print axioms Products.seglen

#check Products.step
#print axioms Products.step

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Products.Chains", "Products.Decode", "Products.Finite", "Products.Data", "Products.LargeSync", "Products.LargeTables", "Products.SmallSync", "Products.SmallTables", "Products.Source", "Products.Target", "Products.Words", "Products.Prune", "Products.Upper", "Products.Tree", "Products"]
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
