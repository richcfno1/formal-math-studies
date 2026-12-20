import Packing
import Exceptions
import Layout
import Stars
import Stable
import Repairs
import Bins
import Tails
import Chain
import Capacity
import Index
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Obstruction

#print Galaxy.tri
#print Galaxy.active
#print Galaxy.Embeds
#print Galaxy.Mono
#print Galaxy.piece
#print Galaxy.Shape
#print Galaxy.Chain
#print Galaxy.Two
#print Galaxy.available
#print Galaxy.ARc
#print Galaxy.AR
#print Galaxy.Conjecture41
#print Galaxy.Pure
#print Galaxy.Front
#print Galaxy.Small
#print Galaxy.Layout
#print Galaxy.Counts
#print Galaxy.Single
#check Galaxy.main
#check Galaxy.ramsey
#check Galaxy.colored
#check Galaxy.ceiling
#check Galaxy.maximum
#check Galaxy.minimum
#check Galaxy.worst
#check Galaxy.Shape.embeds
#check Galaxy.fit
#check Galaxy.one_spare
#check Galaxy.exact_exception
#check Galaxy.packed_iff
#check Galaxy.three_spare
#check Galaxy.two_not_enough
#print axioms Galaxy.tri_zero
#print axioms Galaxy.tri_step
#print axioms Galaxy.tri_formula
#print axioms Galaxy.tri_mono
#print axioms Galaxy.Pure.ab
#print axioms Galaxy.Pure.bc
#print axioms Galaxy.Pure.cd
#print axioms Galaxy.descent
#print axioms Galaxy.front1
#print axioms Galaxy.front2
#print axioms Galaxy.front3
#print axioms Galaxy.front4
#print axioms Galaxy.front5
#print axioms Galaxy.front6
#print axioms Galaxy.front7
#print axioms Galaxy.Small.low
#print axioms Galaxy.stable
#print axioms Galaxy.Layout.ab
#print axioms Galaxy.Layout.cd
#print axioms Galaxy.Layout.flip
#print axioms Galaxy.Fits.ab
#print axioms Galaxy.Fits.cd
#print axioms Galaxy.Fits.flip
#print axioms Galaxy.Pure.layout
#print axioms Galaxy.Pure.fits
#print axioms Galaxy.Layout.raise
#print axioms Galaxy.Fits.raise
#print axioms Galaxy.special4
#print axioms Galaxy.special5
#print axioms Galaxy.special6
#print axioms Galaxy.fill
#print axioms Galaxy.finish
#print axioms Galaxy.long
#print axioms Galaxy.sorted
#print axioms Galaxy.oriented
#print axioms Galaxy.ordered
#print axioms Galaxy.one_spare
#print axioms Galaxy.fit
#print axioms Galaxy.three_spare
#print axioms Galaxy.inject
#print axioms Galaxy.leaf_embedding
#print axioms Galaxy.Shape.embeds
#print axioms Galaxy.piece_sum
#print axioms Galaxy.Shape.size
#print axioms Galaxy.Counts.size
#print axioms Galaxy.mem_bin
#print axioms Galaxy.reduce
#print axioms Galaxy.choose_layer
#print axioms Galaxy.Chain.bound
#print axioms Galaxy.start
#print axioms Galaxy.next
#print axioms Galaxy.Layout.built
#print axioms Galaxy.Fits.realize
#print axioms Galaxy.available.ar
#print axioms Galaxy.maximum
#print axioms Galaxy.attained
#print axioms Galaxy.minimum
#print axioms Galaxy.worst
#print axioms Galaxy.ceiling
#print axioms Galaxy.colored
#print axioms Galaxy.ramsey
#print axioms Galaxy.main
#print axioms Galaxy.Pure.last
#print axioms Galaxy.exact_exception
#print axioms Galaxy.two_not_enough
#print axioms Galaxy.Single.chain
#print axioms Galaxy.Single.pack
#print axioms Galaxy.Shape.mono
#print axioms Galaxy.stars_next
#print axioms Galaxy.Pure.stars
#print axioms Galaxy.packed_iff

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Packing", "Exceptions", "Layout", "Stars", "Stable", "Repairs", "Bins", "Tails", "Chain", "Capacity", "Index", "Obstruction"]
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
