import Sheet
import Pairs
import Interior
import Small
import Deficit
import Profile
import Density
import Anchor
import Projection
import Width
import Words
import Cut
import Lower
import Ramp
import Grid
import Completion
import Safe
import AllMarkers
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Minimum
#print Minimum.freq
#print Minimum.Run
#print Minimum.Crucial
#print Minimum.Target
#print Minimum.Attained
#print Minimum.Conjecture
#check Minimum.run_iff_permutations
#check Minimum.free_forward
#check Minimum.completion_forward
#check Minimum.lower_bound
#check Minimum.construction
#check Minimum.explicit_minimum
#check Minimum.glen_halldorsson_kitaev
#print axioms Minimum.Sheet.big
#print axioms Minimum.Sheet.kp
#print axioms Minimum.Sheet.yp
#print axioms Minimum.Sheet.yk
#print axioms Minimum.Sheet.bounds
#print axioms Minimum.Sheet.diagonal
#print axioms Minimum.Sheet.other
#print axioms Minimum.Sheet.offpos
#print axioms Minimum.Sheet.zero
#print axioms Minimum.Sheet.zero_forces
#print axioms Minimum.Sheet.direction
#print axioms Minimum.Sheet.distinct_aux
#print axioms Minimum.Sheet.distinct
#print axioms Minimum.Sheet.directed_sum
#print axioms Minimum.Sheet.pair_sum
#print axioms Minimum.Sheet.flat_unique
#print axioms Minimum.Sheet.flat_max
#print axioms Minimum.Sheet.last_strong
#print axioms Minimum.many_of_card
#print axioms Minimum.Sheet.bp
#print axioms Minimum.Sheet.unique_y
#print axioms Minimum.Sheet.no_interior
#print axioms Minimum.Sheet.endpoint
#print axioms Minimum.Sheet.halve
#print axioms Minimum.Sheet.separate
#print axioms Minimum.Sheet.nonflat_lower
#print axioms Minimum.Sheet.different
#print axioms Minimum.Sheet.own
#print axioms Minimum.Sheet.smaller
#print axioms Minimum.Sheet.entry
#print axioms Minimum.Sheet.minor_unique
#print axioms Minimum.Sheet.three_sum
#print axioms Minimum.Sheet.missing
#print axioms Minimum.Sheet.three
#print axioms Minimum.Sheet.deficit
#print axioms Minimum.sum_le
#print axioms Minimum.triple
#print axioms Minimum.Profile.kp
#print axioms Minimum.Profile.np
#print axioms Minimum.Profile.less
#print axioms Minimum.Profile.mono
#print axioms Minimum.Profile.inj
#print axioms Minimum.Profile.cmp
#print axioms Minimum.Profile.mem
#print axioms Minimum.Profile.few
#print axioms Minimum.pay
#print axioms Minimum.full
#print axioms Minimum.Profile.abundant
#print axioms Minimum.Profile.clustered
#print axioms Minimum.Profile.gap
#print axioms Minimum.Profile.bp
#print axioms Minimum.Profile.rareN
#print axioms Minimum.Profile.low
#print axioms Minimum.Profile.notgood
#print axioms Minimum.Profile.determinant
#print axioms Minimum.Profile.Anchor.rN
#print axioms Minimum.Profile.Anchor.iN
#print axioms Minimum.Profile.Anchor.yr
#print axioms Minimum.Profile.Anchor.near
#print axioms Minimum.Profile.Anchor.late
#print axioms Minimum.Profile.Anchor.exact_r
#print axioms Minimum.Profile.Anchor.exact_q
#print axioms Minimum.Profile.Anchor.terminal
#print axioms Minimum.Profile.Anchor.small_b
#print axioms Minimum.Profile.rareTick
#print axioms Minimum.Profile.opposed
#print axioms Minimum.Profile.Anchor.lower
#print axioms Minimum.Profile.Anchor.upper
#print axioms Minimum.Profile.Anchor.zeroCase
#print axioms Minimum.Profile.Anchor.lastCase
#print axioms Minimum.Profile.bound
#print axioms Minimum.cumulative
#print axioms Minimum.run_iff_permutations
#print axioms Minimum.freq_reverse
#print axioms Minimum.Run.rev
#print axioms Minimum.free_forward
#print axioms Minimum.completion_forward
#print axioms Minimum.freq_mono
#print axioms Minimum.label_inj
#print axioms Minimum.delta_sum
#print axioms Minimum.sum_labels
#print axioms Minimum.measure
#print axioms Minimum.lower_bound
#print axioms Minimum.split_band
#print axioms Minimum.strips_count
#print axioms Minimum.strips_length
#print axioms Minimum.ramp_count
#print axioms Minimum.ramp_length
#print axioms Minimum.ramp_prefix
#print axioms Minimum.split
#print axioms Minimum.nested
#print axioms Minimum.reached
#print axioms Minimum.band_last
#print axioms Minimum.rep_count
#print axioms Minimum.fill_count
#print axioms Minimum.first_front
#print axioms Minimum.next_fill
#print axioms Minimum.front_count
#print axioms Minimum.stop_count
#print axioms Minimum.fill_length
#print axioms Minimum.front_length
#print axioms Minimum.stop_length
#print axioms Minimum.complete
#print axioms Minimum.total_count
#print axioms Minimum.total_length
#print axioms Minimum.prefix_run
#print axioms Minimum.starts
#print axioms Minimum.run_one
#print axioms Minimum.run_more
#print axioms Minimum.extensions
#print axioms Minimum.alphabet
#print axioms Minimum.prefix_nil
#print axioms Minimum.left_cut
#print axioms Minimum.right_cut
#print axioms Minimum.middle_cut
#print axioms Minimum.Divisible.absent
#print axioms Minimum.small_clear
#print axioms Minimum.merge_clear
#print axioms Minimum.no_runs
#print axioms Minimum.before_count
#print axioms Minimum.before_start
#print axioms Minimum.ramp_low
#print axioms Minimum.ramp_clear
#print axioms Minimum.suffix_low
#print axioms Minimum.without_two
#print axioms Minimum.first_marker
#print axioms Minimum.count_two
#print axioms Minimum.omitted
#print axioms Minimum.outside
#print axioms Minimum.no_head
#print axioms Minimum.no_tail
#print axioms Minimum.all_markers
#print axioms Minimum.stack_clear
#print axioms Minimum.construction
#print axioms Minimum.upper_bound
#print axioms Minimum.explicit_minimum
#print axioms Minimum.glen_halldorsson_kitaev

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Sheet", "Pairs", "Interior", "Small", "Deficit", "Profile", "Density", "Anchor", "Projection", "Width", "Words", "Cut", "Lower", "Ramp", "Grid", "Completion", "Safe", "AllMarkers", "Minimum"]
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
