import Target
import AnalBinom
import Landau
import Walk
import AnalMass
import Tournament
import Minimum
import Analysis
import Realization
import Reflection
import Counts
import Excursion
import Factor
import Ticket
import Pivot
import Half
import Point
import Shuffle
import Estimates
import Stockmeyer
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Literal

#print Score.Scores
#print Score.SCS
#print Score.SSCS
#print Score.Half
#print Score.A
#print Score.Bal
#print Score.Good
#print Score.Low
#print Score.K
#print Score.Estimates
#check Score.scs_bounds
#check Score.sscs_bounds
#check Score.half_count
#check Score.pointing
#check Score.estimates
#check Score.explicit
#check Score.stockmeyer

#print Score.Game
#print Score.Tournament.wins
#print Score.Tournament.arc
#print Score.Sequences
#print Score.number
#check Score.literal

#print axioms Score.ht_add
#print axioms Score.dn_add
#print axioms Score.area_add
#print axioms Score.measure
#print axioms Score.bal_nil
#print axioms Score.Bal.add
#print axioms Score.Bal.left
#print axioms Score.Bal.right
#print axioms Score.Bal.area
#print axioms Score.Bal.len
#print axioms Score.flip_twice
#print axioms Score.flip_add
#print axioms Score.flip_len
#print axioms Score.flip_ht
#print axioms Score.rev_ht
#print axioms Score.flip_area
#print axioms Score.rev_area
#print axioms Score.split_low
#print axioms Score.split_unique
#print axioms Score.Good.append
#print axioms Score.Good.prefix
#print axioms Score.before_zero
#print axioms Score.after_zero
#print axioms Score.all_good
#print axioms Score.Low.good_rev
#print axioms Score.wrap_inj
#print axioms Score.wrap_bal
#print axioms Score.wrap_high
#print axioms Score.wrap_low
#print axioms Score.bin_succ
#print axioms Score.bin_zero
#print axioms Score.bin_count
#print axioms Score.any_count
#print axioms Score.card_pairs
#print axioms Score.slice_index
#print axioms Score.factor
#print axioms Score.low_le
#print axioms Score.good_le
#print axioms Score.sandwich
#print axioms Score.up_len
#print axioms Score.up_bal
#print axioms Score.draw_len
#print axioms Score.draw_range
#print axioms Score.draw_sorted
#print axioms Score.draw_inj
#print axioms Score.draw_onto
#print axioms Score.draw_add
#print axioms Score.draw_sum
#print axioms Score.dn_split
#print axioms Score.draw_prefix
#print axioms Score.half_draw
#print axioms Score.half_count
#print axioms Score.init_count
#print axioms Score.Exc.swap
#print axioms Score.Exc.short
#print axioms Score.Exc.unique
#print axioms Score.Exc.fit
#print axioms Score.marked_split
#print axioms Score.marked_unique
#print axioms Score.Exc.adjoin
#print axioms Score.pivot
#print axioms Score.pivot_unique
#print axioms Score.pivot_valid
#print axioms Score.First.same
#print axioms Score.zero_K
#print axioms Score.k_bounds
#print axioms Score.Bundle.same
#print axioms Score.join_bij
#print axioms Score.same_out
#print axioms Score.shuffle_bij
#print axioms Score.pointing
#print axioms Score.ordinary_point
#print axioms Score.positive_point
#print axioms Score.prefix_central
#print axioms Score.point_sum
#print axioms Score.first_all
#print axioms Score.mark_bounds
#print axioms Score.estimates
#print axioms Score.half_finite
#print axioms Score.Landau.front
#print axioms Score.Landau.same_first
#print axioms Score.Landau.unique
#print axioms Score.Landau.inject
#print axioms Score.Landau.finite
#print axioms Score.Landau.upper
#print axioms Score.Landau.length_stem
#print axioms Score.Landau.stem_bound
#print axioms Score.Landau.stem_sort
#print axioms Score.Landau.stem_inject
#print axioms Score.Landau.sum_succ
#print axioms Score.Landau.stem_prefix
#print axioms Score.Landau.mid_len
#print axioms Score.Landau.mid_val
#print axioms Score.Landau.fill_len
#print axioms Score.Landau.fill_sort
#print axioms Score.Landau.fill_symm
#print axioms Score.Landau.sum_reflect
#print axioms Score.Landau.fill_sum
#print axioms Score.Landau.fill_prefix
#print axioms Score.Landau.complement
#print axioms Score.Landau.choose_identity
#print axioms Score.Landau.extend
#print axioms Score.Landau.strong_fill
#print axioms Score.Landau.lower
#print axioms Score.scs_bounds
#print axioms Score.sscs_bounds
#print axioms Score.twice_moment
#print axioms Score.moment_succ
#print axioms Score.central_conv
#print axioms Score.fourth_lo
#print axioms Score.fourth_hi
#print axioms Score.scaled_nn
#print axioms Score.mass_nn
#print axioms Score.mass_mono
#print axioms Score.scaled_conv
#print axioms Score.mass_conv
#print axioms Score.mass_lower
#print axioms Score.mass_upper
#print axioms Score.mass_sandwich
#print axioms Score.prefix_eq
#print axioms Score.mark_sandwich
#print axioms Score.coeff_sandwich
#print axioms Score.left_transfer
#print axioms Score.right_transfer
#print axioms Score.order_of_bounds
#print axioms Score.fourth_root_eq
#print axioms Score.order_real
#print axioms Score.stockmeyer
#print axioms Score.explicit
#print axioms Score.games
#print axioms Score.inside_count
#print axioms Score.score_sum
#print axioms Score.cut
#print axioms Score.slot_count
#print axioms Score.realize
#print axioms Score.smallest
#print axioms Score.initial
#print axioms Score.sorted_min
#print axioms Score.scores_iff
#print axioms Score.cuts_iff_paths
#print axioms Score.literal_eq
#print axioms Score.literal

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Target", "AnalBinom", "Landau", "Walk", "AnalMass", "Tournament", "Minimum", "Analysis", "Realization", "Reflection", "Counts", "Excursion", "Factor", "Ticket", "Pivot", "Half", "Point", "Shuffle", "Estimates", "Stockmeyer", "Literal"]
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
