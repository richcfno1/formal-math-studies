import Model
import Clock
import Counts
import Palette
import Holes
import Copy
import Blocks
import Local
import Sticks
import Rays
import Propagation
import Mesh
import Lower
import Chain
import Direction
import Angles
import Area
import Bands
import Start
import Sweep
import Large
import Period
import FiniteA
import FiniteB
import FiniteC
import Upper
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Balance.Word
#print Balance.num
#print Balance.Balanced
#print Balance.Match
#print Balance.AtMost
#print Balance.Conjecture
#print Balance.Upper
#print Balance.Lower
#print Balance.Period
#print Balance.exponentSet
#print Balance.Clock.A
#print Balance.Palette.stride
#print Balance.Palette.value
#print Balance.Node.safe
#check Balance.answer
#check Balance.lower
#check Balance.upper
#check Balance.period_iff
#check Balance.ratio_cut
#check Balance.endpoint_lower
#check Balance.endpoint
#check Balance.all_letters
#check Balance.full_endpoint
#print axioms Balance.Clock.pos
#print axioms Balance.Clock.phase_bounds
#print axioms Balance.Clock.AB
#print axioms Balance.Clock.a_mono
#print axioms Balance.Clock.rise
#print axioms Balance.Clock.b_mono
#print axioms Balance.Clock.step
#print axioms Balance.Clock.da_add
#print axioms Balance.Clock.db_add
#print axioms Balance.Clock.da_db
#print axioms Balance.Clock.phase_add
#print axioms Balance.Clock.span
#print axioms Balance.Clock.near
#print axioms Balance.Clock.no_two
#print axioms Balance.Clock.tick_band
#print axioms Balance.Palette.stride_min
#print axioms Balance.Palette.stride_pos
#print axioms Balance.Palette.stride_even
#print axioms Balance.Palette.ordinary
#print axioms Balance.Palette.stride_eq
#print axioms Balance.Palette.ord_iff
#print axioms Balance.Palette.residue_A
#print axioms Balance.Palette.residue_B
#print axioms Balance.quotient_step
#print axioms Balance.count_residue
#print axioms Balance.count_near
#print axioms Balance.Palette.balanced
#print axioms Balance.Copy.proj
#print axioms Balance.Copy.count_shift
#print axioms Balance.Copy.phase_shift
#print axioms Balance.Copy.has_A
#print axioms Balance.Copy.rare
#print axioms Balance.Copy.ordinary
#print axioms Balance.Copy.both
#print axioms Balance.Copy.pure
#print axioms Balance.Copy.jumps
#print axioms Balance.Copy.ordinary_pos
#print axioms Balance.Copy.two_or_single
#print axioms Balance.Copy.first_range
#print axioms Balance.Copy.remaining
#print axioms Balance.Ray.len_plus
#print axioms Balance.Ray.err_plus
#print axioms Balance.Node.root_regular
#print axioms Balance.Node.root_len
#print axioms Balance.Node.root_aligned
#print axioms Balance.Node.step_len
#print axioms Balance.Node.step_regular
#print axioms Balance.Node.branch_bounds
#print axioms Balance.Node.step_aligned
#print axioms Balance.Node.det_error
#print axioms Balance.Node.scale
#print axioms Balance.Node.err_pos
#print axioms Balance.Node.up
#print axioms Balance.Node.up_len
#print axioms Balance.Copy.spread
#print axioms Balance.Copy.unwrap
#print axioms Balance.Copy.mesh
#print axioms Balance.Node.integer_basis
#print axioms Balance.Node.coords
#print axioms Balance.Node.Covered.bounds
#print axioms Balance.Node.prepend
#print axioms Balance.Node.protection
#print axioms Balance.Node.construct
#print axioms Balance.Node.separation
#print axioms Balance.Node.square_product
#print axioms Balance.Node.forced
#print axioms Balance.Node.free_after
#print axioms Balance.Node.swapping
#print axioms Balance.Node.wide_next
#print axioms Balance.Node.choose_step
#print axioms Balance.Node.Sound.turn
#print axioms Balance.Node.Sound.unit
#print axioms Balance.Node.Sound.nest
#print axioms Balance.Node.Sound.closed
#print axioms Balance.Node.Sound.exists_limit
#print axioms Balance.Node.Sound.tail
#print axioms Balance.Node.Sound.low
#print axioms Balance.Node.Sound.range
#print axioms Balance.Node.base_estimate
#print axioms Balance.Node.exit_bound
#print axioms Balance.Node.resistant_back
#print axioms Balance.Node.Sound.resist
#print axioms Balance.Node.Sound.full
#print axioms Balance.Node.Sound.chain
#print axioms Balance.Node.ratio_of_turn
#print axioms Balance.Node.root_odd
#print axioms Balance.Node.root_even
#print axioms Balance.Node.setup
#print axioms Balance.Node.side_odd
#print axioms Balance.Node.unfold_upper
#print axioms Balance.Node.large_upper
#print axioms Balance.Node.branch_unit
#print axioms Balance.Node.Band.transform
#print axioms Balance.Node.transport_band
#print axioms Balance.Node.transport_unit
#print axioms Balance.Node.branch_cont
#print axioms Balance.Node.transport_fixed
#print axioms Balance.Node.periodic_band
#print axioms Balance.Node.row_of_sweep
#print axioms Balance.Node.out_of_lat
#print axioms Balance.Node.exclude
#print axioms Balance.Node.scan_sound
#print axioms Balance.Node.dominates_walk
#print axioms Balance.Node.scale_row
#print axioms Balance.Node.return_sound
#print axioms Balance.Node.endpoint
#print axioms Balance.Node.pass
#print axioms Balance.Node.Covered.shorten
#print axioms Balance.Node.cycle
#print axioms Balance.Node.tune_sound
#print axioms Balance.Node.validated
#print axioms Balance.size11
#print axioms Balance.size12
#print axioms Balance.size13
#print axioms Balance.size14
#print axioms Balance.size15
#print axioms Balance.size16
#print axioms Balance.size17
#print axioms Balance.size18
#print axioms Balance.size19
#print axioms Balance.size20
#print axioms Balance.size21
#print axioms Balance.size22
#print axioms Balance.size23
#print axioms Balance.size24
#print axioms Balance.size25
#print axioms Balance.size26
#print axioms Balance.size27
#print axioms Balance.size28
#print axioms Balance.size29
#print axioms Balance.size30
#print axioms Balance.size31
#print axioms Balance.size32
#print axioms Balance.size33
#print axioms Balance.size34
#print axioms Balance.size35
#print axioms Balance.size36
#print axioms Balance.size37
#print axioms Balance.size38
#print axioms Balance.size39
#print axioms Balance.size40
#print axioms Balance.size41
#print axioms Balance.size42
#print axioms Balance.size43
#print axioms Balance.size44
#print axioms Balance.size45
#print axioms Balance.size46
#print axioms Balance.size47
#print axioms Balance.size48
#print axioms Balance.size49
#print axioms Balance.size50
#print axioms Balance.size51
#print axioms Balance.size52
#print axioms Balance.size53
#print axioms Balance.size54
#print axioms Balance.size55
#print axioms Balance.size56
#print axioms Balance.size57
#print axioms Balance.size58
#print axioms Balance.size59
#print axioms Balance.size60
#print axioms Balance.size61
#print axioms Balance.size62
#print axioms Balance.size63
#print axioms Balance.size64
#print axioms Balance.size65
#print axioms Balance.size66
#print axioms Balance.size67
#print axioms Balance.size68
#print axioms Balance.size69
#print axioms Balance.size70
#print axioms Balance.size71
#print axioms Balance.size72
#print axioms Balance.size73
#print axioms Balance.size74
#print axioms Balance.size75
#print axioms Balance.size76
#print axioms Balance.size77
#print axioms Balance.size78
#print axioms Balance.size79
#print axioms Balance.size80
#print axioms Balance.size81
#print axioms Balance.size82
#print axioms Balance.upper
#print axioms Balance.num_cat
#print axioms Balance.num_head
#print axioms Balance.num_hit
#print axioms Balance.num_mono
#print axioms Balance.multiply_bounds
#print axioms Balance.compare_total
#print axioms Balance.tight
#print axioms Balance.box
#print axioms Balance.fixed_multiple
#print axioms Balance.factorial_period
#print axioms Balance.aligned_all
#print axioms Balance.middle
#print axioms Balance.square
#print axioms Balance.Sparse.of_not
#print axioms Balance.Sparse.adj
#print axioms Balance.Sparse.full
#print axioms Balance.Sparse.next
#print axioms Balance.build_sticks
#print axioms Balance.Sticks.adjacent
#print axioms Balance.Sticks.collide
#print axioms Balance.Sticks.cross
#print axioms Balance.Sticks.right
#print axioms Balance.Sticks.left
#print axioms Balance.Sticks.jump
#print axioms Balance.Sticks.not_together
#print axioms Balance.Sticks.propagates_short
#print axioms Balance.Sticks.propagates_long
#print axioms Balance.Sticks.exclusive
#print axioms Balance.Sticks.start
#print axioms Balance.Sticks.periodic_line
#print axioms Balance.lower
#print axioms Balance.period_iff
#print axioms Balance.ratio_cut
#print axioms Balance.endpoint_lower
#print axioms Balance.endpoint
#print axioms Balance.answer
#print axioms Balance.all_letters
#print axioms Balance.full_endpoint

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Model", "Clock", "Counts", "Palette", "Holes", "Copy", "Blocks", "Local", "Sticks", "Rays", "Propagation", "Mesh", "Lower", "Chain", "Direction", "Angles", "Area", "Bands", "Start", "Sweep", "Large", "Period", "FiniteA", "FiniteB", "FiniteC", "Upper", "Answer"]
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
