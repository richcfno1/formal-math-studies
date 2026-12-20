import URT.Basic
import URT.Clock
import URT.Literal
import URT.Lower
import URT.Small.Core
import URT.Base
import URT.Layout
import Endpoint
import URT.Small.Test
import URT.Mask
import URT.Signal
import URT.Letters
import URT.Small.C10
import URT.Small.C11
import URT.Small.C12
import URT.Small.C13
import URT.Small.C14
import URT.Small.C15
import URT.Small.C16
import URT.Small.C17
import URT.Small.C18
import URT.Small.C19
import URT.Small.C20
import URT.Small.C21
import URT.Small.C4
import URT.Small.C5
import URT.Small.C6
import URT.Small.C7
import URT.Small.C8
import URT.Small.C9
import URT.Small.Flow
import URT.Cert
import URT.Wide
import URT.Location
import URT.Small.Decode
import URT.Finite.C10
import URT.Finite.C11
import URT.Finite.C12
import URT.Finite.C6
import URT.Finite.C7
import URT.Finite.C8
import URT.Finite.C9
import URT.Pairs
import URT.Small.Block
import URT.Rows
import URT.Small.Fixed
import URT.Forward
import URT.Reverse
import URT.Small.Drop
import URT.Large
import URT.Small.Long
import URT.Small.Sample
import URT.Small.Signals
import URT.Small.Paint
import URT.Small.Local
import URT.Small.Word
import URT.Small
import URT
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Threshold

#print axioms URT.Finite.delta_bit
#print axioms URT.Finite.different
#print axioms URT.Finite.lanes_bit
#print axioms URT.Finite.low_bit
#print axioms URT.Finite.reaches
#print axioms URT.Finite.reduce
#print axioms URT.Finite.span_mono
#print axioms URT.Finite.step_ok
#print axioms URT.Finite.twice_bit
#print axioms URT.Layout.F
#print axioms URT.Layout.G
#print axioms URT.Layout.X
#print axioms URT.Layout.Y
#print axioms URT.Layout.aa_gap
#print axioms URT.Layout.active_eq
#print axioms URT.Layout.active_lt
#print axioms URT.Layout.active_sep
#print axioms URT.Layout.active_slot
#print axioms URT.Layout.anchored
#print axioms URT.Layout.at_slot
#print axioms URT.Layout.backward
#print axioms URT.Layout.backward_close
#print axioms URT.Layout.bound
#print axioms URT.Layout.bounds
#print axioms URT.Layout.cases_at
#print axioms URT.Layout.consecutive
#print axioms URT.Layout.coverage
#print axioms URT.Layout.cycle
#print axioms URT.Layout.describe
#print axioms URT.Layout.distance
#print axioms URT.Layout.endCount
#print axioms URT.Layout.fixed
#print axioms URT.Layout.forward
#print axioms URT.Layout.from_same
#print axioms URT.Layout.gap
#print axioms URT.Layout.index
#print axioms URT.Layout.jump_turn
#print axioms URT.Layout.letter_gap
#print axioms URT.Layout.mono
#print axioms URT.Layout.more
#print axioms URT.Layout.near
#print axioms URT.Layout.next_res
#print axioms URT.Layout.no_back_aa
#print axioms URT.Layout.no_cross
#print axioms URT.Layout.no_long_rev
#print axioms URT.Layout.not_next
#print axioms URT.Layout.other
#print axioms URT.Layout.pair_flip
#print axioms URT.Layout.pairs
#print axioms URT.Layout.pos
#print axioms URT.Layout.residue_sep
#print axioms URT.Layout.residue_small
#print axioms URT.Layout.reverse_pair
#print axioms URT.Layout.same_row
#print axioms URT.Layout.span_bound
#print axioms URT.Layout.step
#print axioms URT.Layout.step_turn
#print axioms URT.Layout.three
#print axioms URT.Layout.three_have
#print axioms URT.Layout.two
#print axioms URT.Layout.two_active
#print axioms URT.Layout.two_have
#print axioms URT.Layout.upper
#print axioms URT.Paper.actual_infimum
#print axioms URT.Paper.conjecture_one
#print axioms URT.Paper.endpoint
#print axioms URT.Paper.forced
#print axioms URT.Paper.formula
#print axioms URT.Paper.from_pair
#print axioms URT.Paper.full_interval
#print axioms URT.Paper.fwd_iff
#print axioms URT.Paper.infimum
#print axioms URT.Paper.interval
#print axioms URT.Paper.join
#print axioms URT.Paper.length
#print axioms URT.Paper.limits
#print axioms URT.Paper.ratio
#print axioms URT.Paper.rev_iff
#print axioms URT.Paper.safe_iff
#print axioms URT.Paper.to_pair
#print axioms URT.Small.Config.Algebra.dpos
#print axioms URT.Small.Config.Algebra.fpos
#print axioms URT.Small.Config.Algebra.wpos
#print axioms URT.Small.Config.Wbound
#print axioms URT.Small.Config.appears
#print axioms URT.Small.Config.atBit
#print axioms URT.Small.Config.baseKernel
#print axioms URT.Small.Config.bijRen
#print axioms URT.Small.Config.bitCell
#print axioms URT.Small.Config.blockStep
#print axioms URT.Small.Config.capSmall
#print axioms URT.Small.Config.cell
#print axioms URT.Small.Config.cleanFixed
#print axioms URT.Small.Config.descend
#print axioms URT.Small.Config.direct
#print axioms URT.Small.Config.emit
#print axioms URT.Small.Config.firstBit
#print axioms URT.Small.Config.firstDrop
#print axioms URT.Small.Config.fixed
#print axioms URT.Small.Config.flows
#print axioms URT.Small.Config.followDigit
#print axioms URT.Small.Config.forward
#print axioms URT.Small.Config.head
#print axioms URT.Small.Config.intertwine
#print axioms URT.Small.Config.kernelFits
#print axioms URT.Small.Config.kernelSafe
#print axioms URT.Small.Config.largeStep
#print axioms URT.Small.Config.lastTwice
#print axioms URT.Small.Config.liftBit
#print axioms URT.Small.Config.longForward
#print axioms URT.Small.Config.markerSmall
#print axioms URT.Small.Config.mismatch
#print axioms URT.Small.Config.originScale
#print axioms URT.Small.Config.previous
#print axioms URT.Small.Config.promote
#print axioms URT.Small.Config.replace
#print axioms URT.Small.Config.returns
#print axioms URT.Small.Config.reverse
#print axioms URT.Small.Config.safeY
#print axioms URT.Small.Config.sample
#print axioms URT.Small.Config.sampleIndex
#print axioms URT.Small.Config.scaleDown
#print axioms URT.Small.Config.secondBit
#print axioms URT.Small.Config.segmentBit
#print axioms URT.Small.Config.shrinkPeriod
#print axioms URT.Small.Config.signals
#print axioms URT.Small.Config.theoremFive
#print axioms URT.Small.Config.undo
#print axioms URT.Small.Config.upper
#print axioms URT.Small.Config.well
#print axioms URT.Small.Config.withinSample
#print axioms URT.Small.Perm.comp
#print axioms URT.Small.Plane.next
#print axioms URT.Small.Plane.project
#print axioms URT.Small.Plane.shift
#print axioms URT.Small.Rule.Allowed.pos
#print axioms URT.Small.Rule.align
#print axioms URT.Small.Rule.down
#print axioms URT.Small.Rule.exactSlot
#print axioms URT.Small.Rule.halfAt
#print axioms URT.Small.Rule.pairAt
#print axioms URT.Small.Rule.position
#print axioms URT.Small.Rule.push
#print axioms URT.Small.Rule.slide
#print axioms URT.Small.Tracks.advance
#print axioms URT.Small.Tracks.decode
#print axioms URT.Small.Tracks.equalIf
#print axioms URT.Small.Tracks.follow
#print axioms URT.Small.Tracks.forward
#print axioms URT.Small.Tracks.near
#print axioms URT.Small.Tracks.next
#print axioms URT.Small.Tracks.out
#print axioms URT.Small.Tracks.recover
#print axioms URT.Small.Tracks.reverse
#print axioms URT.Small.Tracks.right
#print axioms URT.Small.Tracks.segment
#print axioms URT.Small.Tracks.slot
#print axioms URT.Small.Tracks.visible
#print axioms URT.Small.bit_low
#print axioms URT.Small.bit_packed
#print axioms URT.Small.checked10
#print axioms URT.Small.checked11
#print axioms URT.Small.checked12
#print axioms URT.Small.checked13
#print axioms URT.Small.checked14
#print axioms URT.Small.checked15
#print axioms URT.Small.checked16
#print axioms URT.Small.checked17
#print axioms URT.Small.checked18
#print axioms URT.Small.checked19
#print axioms URT.Small.checked20
#print axioms URT.Small.checked21
#print axioms URT.Small.checked4
#print axioms URT.Small.checked5
#print axioms URT.Small.checked6
#print axioms URT.Small.checked7
#print axioms URT.Small.checked8
#print axioms URT.Small.checked9
#print axioms URT.Small.diff_zero
#print axioms URT.Small.indexLeft
#print axioms URT.Small.markRead
#print axioms URT.Small.maskLogic
#print axioms URT.Small.member
#print axioms URT.Small.mirror_hit
#print axioms URT.Small.rank_le
#print axioms URT.Small.rank_unique
#print axioms URT.Small.runPerm
#print axioms URT.Small.second
#print axioms URT.Small.spread_hit
#print axioms URT.Small.spread_zero
#print axioms URT.Small.tauPerm
#print axioms URT.Small.third
#print axioms URT.Small.track
#print axioms URT.Window.adjacent
#print axioms URT.Window.collisions
#print axioms URT.Window.exampleFree
#print axioms URT.Window.full
#print axioms URT.Window.impossible
#print axioms URT.Window.noPair
#print axioms URT.Window.separated
#print axioms URT.Window.twoApart
#print axioms URT.clocks
#print axioms URT.large_upper
#print axioms URT.lower
#print axioms URT.prefix_exact
#print axioms URT.prefix_lower
#print axioms URT.sharp
#print axioms URT.signalAvoid
#print axioms URT.signalCycle
#print axioms URT.signalDistinguish
#print axioms URT.signalHit
#print axioms URT.signalPow
#print axioms URT.signalResidue
#print axioms URT.signalSpan
#print axioms URT.signalStep
#print axioms URT.signalTriple
#print axioms URT.signalWindow
#print axioms URT.signalZero
#print axioms URT.small_upper
#print axioms URT.upgrade
#print axioms URT.upper
#print axioms URT.wide
#print axioms URT.wideFactor
#print axioms URT.wideFlip
#print axioms URT.wideHigh
#print axioms URT.wideLow
#print axioms URT.widePower
#print axioms URT.wideRow
#print axioms URT.wideSize
#print axioms URT.wideSlot
#print axioms URT.wideSpan
#print axioms URT.wideWithin
#print axioms URT.wideWrap

#check URT.Paper.actual_infimum

#check URT.Paper.endpoint

#check URT.Paper.full_interval

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["URT.Basic", "URT.Clock", "URT.Literal", "URT.Lower", "URT.Small.Core", "URT.Base", "URT.Layout", "Endpoint", "URT.Small.Test", "URT.Mask", "URT.Signal", "URT.Letters", "URT.Small.C10", "URT.Small.C11", "URT.Small.C12", "URT.Small.C13", "URT.Small.C14", "URT.Small.C15", "URT.Small.C16", "URT.Small.C17", "URT.Small.C18", "URT.Small.C19", "URT.Small.C20", "URT.Small.C21", "URT.Small.C4", "URT.Small.C5", "URT.Small.C6", "URT.Small.C7", "URT.Small.C8", "URT.Small.C9", "URT.Small.Flow", "URT.Cert", "URT.Wide", "URT.Location", "URT.Small.Decode", "URT.Finite.C10", "URT.Finite.C11", "URT.Finite.C12", "URT.Finite.C6", "URT.Finite.C7", "URT.Finite.C8", "URT.Finite.C9", "URT.Pairs", "URT.Small.Block", "URT.Rows", "URT.Small.Fixed", "URT.Forward", "URT.Reverse", "URT.Small.Drop", "URT.Large", "URT.Small.Long", "URT.Small.Sample", "URT.Small.Signals", "URT.Small.Paint", "URT.Small.Local", "URT.Small.Word", "URT.Small", "URT", "Threshold"]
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
