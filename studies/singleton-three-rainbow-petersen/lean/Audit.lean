import Basis
import Capacity
import Columns
import Ideal
import Overlap
import Alignment
import Slopes
import Gaps
import Runs
import Construction
import Long
import Short
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Singleton.Ink
#print Singleton.covered
#print Singleton.Period
#print Singleton.Dominating
#print Singleton.weight
#print Singleton.Attains
#print Singleton.Minimum
#print Singleton.Conjecture1
#print Singleton.inside
#print Singleton.outside
#print Singleton.Twist
#print Singleton.Legal
#check Singleton.solution
#check Singleton.columns
#check Singleton.follow
#check Singleton.cluster
#check Singleton.smallUpper
#check Singleton.construction
#check Singleton.lower
#check Singleton.upper
#check Singleton.eighteen
#print axioms Singleton.rot_total
#print axioms Singleton.turn_cost
#print axioms Singleton.six
#print axioms Singleton.rev_rot
#print axioms Singleton.rot_rev
#print axioms Singleton.turn_ok
#print axioms Singleton.panelTwist
#print axioms Singleton.onGraph
#print axioms Singleton.flat
#print axioms Singleton.count
#print axioms Singleton.columns
#print axioms Singleton.mass_bounds
#print axioms Singleton.mass_pos
#print axioms Singleton.covered_pos
#print axioms Singleton.covered_symm
#print axioms Singleton.covered_triple
#print axioms Singleton.unique
#print axioms Singleton.cost_bound
#print axioms Singleton.inside_bound
#print axioms Singleton.outer_bound
#print axioms Singleton.face
#print axioms Singleton.outer_zero
#print axioms Singleton.differing
#print axioms Singleton.fits_size
#print axioms Singleton.sameTile
#print axioms Singleton.congrIdx
#print axioms Singleton.idx_fin
#print axioms Singleton.asTile
#print axioms Singleton.turn_tile
#print axioms Singleton.sizeX
#print axioms Singleton.sizeY
#print axioms Singleton.tile_cost
#print axioms Singleton.complement
#print axioms Singleton.rows_all
#print axioms Singleton.library
#print axioms Singleton.goodTile
#print axioms Singleton.core
#print axioms Singleton.perfect
#print axioms Singleton.hit_bound
#print axioms Singleton.full
#print axioms Singleton.simultaneous
#print axioms Singleton.limit
#print axioms Singleton.separate
#print axioms Singleton.strongWeak
#print axioms Singleton.strongStrong
#print axioms Singleton.weakWeak
#print axioms Singleton.catalogue
#print axioms Singleton.nextCompat
#print axioms Singleton.allCompat
#print axioms Singleton.eligible
#print axioms Singleton.adj
#print axioms Singleton.neighbors
#print axioms Singleton.aligned
#print axioms Singleton.extension
#print axioms Singleton.twoHits
#print axioms Singleton.reverse_out
#print axioms Singleton.weakDifferent
#print axioms Singleton.oneGap
#print axioms Singleton.twoGap
#print axioms Singleton.threeGap
#print axioms Singleton.slide
#print axioms Singleton.same
#print axioms Singleton.shift
#print axioms Singleton.budget
#print axioms Singleton.small
#print axioms Singleton.findPair
#print axioms Singleton.pairReady
#print axioms Singleton.extend
#print axioms Singleton.follow
#print axioms Singleton.noReturn
#print axioms Singleton.large
#print axioms Singleton.square
#print axioms Singleton.rv
#print axioms Singleton.rt
#print axioms Singleton.sides
#print axioms Singleton.localBlock
#print axioms Singleton.minSpoke
#print axioms Singleton.charge
#print axioms Singleton.parity
#print axioms Singleton.spokeSum
#print axioms Singleton.tax
#print axioms Singleton.smallCase
#print axioms Singleton.lower
#print axioms Singleton.rollStep
#print axioms Singleton.extendTwist
#print axioms Singleton.reduceLegal
#print axioms Singleton.packStep
#print axioms Singleton.standard
#print axioms Singleton.last
#print axioms Singleton.packLegal
#print axioms Singleton.construction
#print axioms Singleton.smallUpper
#print axioms Singleton.cluster
#print axioms Singleton.upper
#print axioms Singleton.minimum
#print axioms Singleton.eighteen
#print axioms Singleton.solution

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Capacity", "Columns", "Ideal", "Overlap", "Alignment", "Slopes", "Gaps", "Runs", "Construction", "Long", "Short", "Answer"]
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
