import Grid
import Board
import RankCount
import Tiles
import Cut
import RankChains
import Band
import Draw
import Frame
import Plain
import RankBlue
import Joins
import Conflicts
import HeightCore
import Reductions
import Picture
import Height
import Recursion
import Flux
import Upper
import Rows
import Lower
import Journal
import Geometry
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import AllOrders
open OddGrids

#print OddGrids.grid
#print OddGrids.UnitStep
#print OddGrids.Diagonal
#print OddGrids.Selection
#print OddGrids.touch
#print OddGrids.Packing
#print OddGrids.D
#print OddGrids.T
#print OddGrids.bonus
#print OddGrids.Node
#print OddGrids.Legal
#print OddGrids.Lines
#print OddGrids.Weave
#print OddGrids.Braided
#print OddGrids.rowCount
#print OddGrids.picture
#print OddGrids.Fits
#print OddGrids.RankBound
#check OddGrids.touches
#check OddGrids.identical
#check OddGrids.separated
#check OddGrids.rankBound
#check OddGrids.areaBound
#check OddGrids.possible
#check OddGrids.choose
#check OddGrids.rowSum
#check OddGrids.construct
#check OddGrids.optimum
#check OddGrids.oddRectangles
#check OddGrids.conjecture
#check OddGrids.allOdd
#print axioms OddGrids.box
#print axioms OddGrids.area
#print axioms OddGrids.rank_interval
#print axioms OddGrids.rank_count
#print axioms OddGrids.rank_choose
#print axioms OddGrids.rank_ge
#print axioms OddGrids.inc_choose
#print axioms OddGrids.dec_choose
#print axioms OddGrids.inc_mono
#print axioms OddGrids.inc_coords
#print axioms OddGrids.inc_lipschitz
#print axioms OddGrids.inc_grows
#print axioms OddGrids.dec_coords
#print axioms OddGrids.dec_insert
#print axioms OddGrids.dec_cap
#print axioms OddGrids.dec_order
#print axioms OddGrids.padded_mono
#print axioms OddGrids.padded_lip
#print axioms OddGrids.padded_coords
#print axioms OddGrids.red_rises
#print axioms OddGrids.rise_cap
#print axioms OddGrids.rise_label_injective
#print axioms OddGrids.flat_label
#print axioms OddGrids.flat_order
#print axioms OddGrids.rising_count
#print axioms OddGrids.flat_count
#print axioms OddGrids.rankBound
#print axioms OddGrids.shrink
#print axioms OddGrids.Diagonal.evenY
#print axioms OddGrids.Diagonal.ordered
#print axioms OddGrids.sameSource
#print axioms OddGrids.sameTarget
#print axioms OddGrids.localCell
#print axioms OddGrids.enters
#print axioms OddGrids.Precedes.trans
#print axioms OddGrids.closed
#print axioms OddGrids.nonloop
#print axioms OddGrids.separated
#print axioms OddGrids.lost
#print axioms OddGrids.restrict
#print axioms OddGrids.areaBound
#print axioms OddGrids.normal_turn
#print axioms OddGrids.Legal.swap
#print axioms OddGrids.Can.mirror
#print axioms OddGrids.Legal.turn
#print axioms OddGrids.Lines.turn
#print axioms OddGrids.Lines.rev
#print axioms OddGrids.Can.rotate
#print axioms OddGrids.idle
#print axioms OddGrids.simple
#print axioms OddGrids.baseRed
#print axioms OddGrids.baseBlue
#print axioms OddGrids.frameRed
#print axioms OddGrids.frameBlue
#print axioms OddGrids.frameLegal
#print axioms OddGrids.frame
#print axioms OddGrids.bandLegal
#print axioms OddGrids.bandRowR
#print axioms OddGrids.bandColR
#print axioms OddGrids.bandRowB
#print axioms OddGrids.bandColB
#print axioms OddGrids.redLines
#print axioms OddGrids.blueLines
#print axioms OddGrids.glue
#print axioms OddGrids.normalGlue
#print axioms OddGrids.peelR
#print axioms OddGrids.peelB
#print axioms OddGrids.peelH
#print axioms OddGrids.possible
#print axioms OddGrids.cutCount
#print axioms OddGrids.cutBox
#print axioms OddGrids.incoming
#print axioms OddGrids.beforeInj
#print axioms OddGrids.drawUnit
#print axioms OddGrids.reflectUnit
#print axioms OddGrids.targetDraw
#print axioms OddGrids.sourceDraw
#print axioms OddGrids.cellDraw
#print axioms OddGrids.freeDraw
#print axioms OddGrids.freeReflect
#print axioms OddGrids.crossed
#print axioms OddGrids.unreflect
#print axioms OddGrids.sameSquare
#print axioms OddGrids.interference
#print axioms OddGrids.disjointCells
#print axioms OddGrids.unlike
#print axioms OddGrids.pictureCount
#print axioms OddGrids.listed
#print axioms OddGrids.pictureStep
#print axioms OddGrids.endpoints
#print axioms OddGrids.choose
#print axioms OddGrids.tally
#print axioms OddGrids.advanceFlux
#print axioms OddGrids.flow
#print axioms OddGrids.evenCell
#print axioms OddGrids.oddCell
#print axioms OddGrids.sliceSum
#print axioms OddGrids.scores
#print axioms OddGrids.rowSum
#print axioms OddGrids.realize
#print axioms OddGrids.longEnough
#print axioms OddGrids.splitWidth
#print axioms OddGrids.construct
#print axioms OddGrids.bonus_iff
#print axioms OddGrids.optimum
#print axioms OddGrids.oddRectangles
#print axioms OddGrids.halfway
#print axioms OddGrids.middle
#print axioms OddGrids.interior
#print axioms OddGrids.position
#print axioms OddGrids.noInteger
#print axioms OddGrids.sameFloor
#print axioms OddGrids.insideCell
#print axioms OddGrids.touches
#print axioms OddGrids.identical
#print axioms OddGrids.conjecture
#print axioms OddGrids.allOrders
#print axioms OddGrids.allOdd

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Grid", "Board", "RankCount", "Tiles", "Cut", "RankChains", "Band", "Draw", "Frame", "Plain", "RankBlue", "Joins", "Conflicts", "HeightCore", "Reductions", "Picture", "Height", "Recursion", "Flux", "Upper", "Rows", "Lower", "Journal", "Geometry", "AllOrders"]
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
