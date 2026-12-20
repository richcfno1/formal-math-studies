import Words
import Local
import Ends
import Align
import Decode
import Split
import Weights
import Lower
import Morphism
import Optimal
import Twins
import Classify
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal

#print Borders.Word
#print Borders.Period
#print Borders.periods
#print Borders.count
#check Borders.mem_periods
#print Borders.HasOverlap
#print Borders.Free
#print Borders.Copy
#check Borders.free_iff
#print Borders.Near
#print Borders.Long
#print Borders.Cut
#print Borders.mu
#print Borders.gamma
#print Borders.crop
#print Borders.A
#print Borders.size
#print Borders.article
#print Borders.lengthAt
#check Borders.seed_digits
#check Borders.article_rec
#check Borders.trims
#print Borders.weight
#print Borders.offset
#print Borders.Bound
#check Borders.invariant
#check Borders.construction
#print Borders.Claim
#check Borders.journal
#print Borders.Twin
#check Borders.full
#check Borders.exact_class

#print axioms Borders.mem_periods
#print axioms Borders.Free.near
#print axioms Borders.every_iff
#print axioms Borders.tally_eq
#print axioms Borders.hit_iff
#print axioms Borders.count_ends
#print axioms Borders.direct
#print axioms Borders.pack
#print axioms Borders.hit_congr
#print axioms Borders.ends_congr
#print axioms Borders.weight_congr
#print axioms Borders.offset_congr
#print axioms Borders.count_congr
#print axioms Borders.near_check
#print axioms Borders.free_of_check
#print axioms Borders.small_checked
#print axioms Borders.small
#print axioms Borders.pairs
#print axioms Borders.check_of_free
#print axioms Borders.firstFive
#print axioms Borders.suffix
#print axioms Borders.basic_bound
#print axioms Borders.short_bound
#print axioms Borders.no3
#print axioms Borders.double_exists
#print axioms Borders.noMiddle
#print axioms Borders.separated
#print axioms Borders.doubles
#print axioms Borders.alignment
#print axioms Borders.odd_short
#print axioms Borders.shift_mu
#print axioms Borders.decompose
#print axioms Borders.Cut.at_shift
#print axioms Borders.Cut.even
#print axioms Borders.Cut.descend
#print axioms Borders.Cut.right_read
#print axioms Borders.Cut.elim_even
#print axioms Borders.Cut.elim_odd
#print axioms Borders.Cut.balance
#print axioms Borders.all_steps
#print axioms Borders.fits
#print axioms Borders.weight_lo
#print axioms Borders.offset_range
#print axioms Borders.propagate
#print axioms Borders.Cut.carry
#print axioms Borders.invariant
#print axioms Borders.lower
#print axioms Borders.tight_of_optimal
#print axioms Borders.Tight.longer
#print axioms Borders.alternate
#print axioms Borders.pair
#print axioms Borders.Free.expand
#print axioms Borders.Free.gamma_preserved
#print axioms Borders.gamma_letters
#print axioms Borders.gamma_extra
#print axioms Borders.size_min
#print axioms Borders.size_eq
#print axioms Borders.extremal
#print axioms Borders.exact_count
#print axioms Borders.seed_digits
#print axioms Borders.construction
#print axioms Borders.shortest
#print axioms Borders.Twin.free
#print axioms Borders.Twin.count_eq
#print axioms Borders.Twin.lift
#print axioms Borders.seed_checked
#print axioms Borders.seed_unique
#print axioms Borders.first_step
#print axioms Borders.second_step
#print axioms Borders.classify
#print axioms Borders.unique_shortest
#print axioms Borders.free_iff
#print axioms Borders.article_rec
#print axioms Borders.trims
#print axioms Borders.journal
#print axioms Borders.full
#print axioms Borders.exact_class

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Words", "Local", "Ends", "Align", "Decode", "Split", "Weights", "Lower", "Morphism", "Optimal", "Twins", "Classify", "Journal"]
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
