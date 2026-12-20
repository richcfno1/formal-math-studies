import Windows
import Compare
import LiftCaps
import Maximum
import Peak
import Parts
import PolynomialCount
import Marked
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Li
#print FixedParts.window
#print FixedParts.Compare
#print FixedParts.W
#print FixedParts.Bounds
#print FixedParts.bounded
#print FixedParts.exactAt
#print FixedParts.caps
#print FixedParts.term
#print FixedParts.Unimodal
#print FixedParts.StrongLC
#print FixedParts.weighted
#print FixedParts.words
#print FixedParts.Fits
#print FixedParts.compositions
#print FixedParts.marked
#print FixedParts.poly
#print FixedParts.multinomial
#print FixedParts.T
#check FixedParts.compare_counts
#check FixedParts.compare_raise
#check FixedParts.lift_step
#check FixedParts.split_maximum
#check FixedParts.term_compare
#check FixedParts.strong
#check FixedParts.weighted_strong
#check FixedParts.unimodal
#check FixedParts.compositions_spec
#check FixedParts.exact_card
#check FixedParts.marked_spec
#check FixedParts.weighted_card
#check FixedParts.coefficient
#check FixedParts.li_compositions
#check FixedParts.li_strong
#check FixedParts.li_log_concave
#check FixedParts.conjecture4_unimodal
#check FixedParts.known_example
#print axioms FixedParts.window_shift
#print axioms FixedParts.window_forward
#print axioms FixedParts.across
#print axioms FixedParts.intervals
#print axioms FixedParts.Compare.same
#print axioms FixedParts.Compare.extend
#print axioms FixedParts.compare_counts
#print axioms FixedParts.counts_mono
#print axioms FixedParts.counts_neg
#print axioms FixedParts.exchange
#print axioms FixedParts.counts_perm
#print axioms FixedParts.raise_cap
#print axioms FixedParts.compare_raise
#print axioms FixedParts.ratios
#print axioms FixedParts.join
#print axioms FixedParts.front
#print axioms FixedParts.partial_lift
#print axioms FixedParts.all_lift
#print axioms FixedParts.lift_self
#print axioms FixedParts.lift_compare
#print axioms FixedParts.lift_step
#print axioms FixedParts.telescoping
#print axioms FixedParts.split_maximum
#print axioms FixedParts.caps_step
#print axioms FixedParts.separated
#print axioms FixedParts.caps_ordered
#print axioms FixedParts.term_compare
#print axioms FixedParts.strong
#print axioms FixedParts.log_concave
#print axioms FixedParts.beyond
#print axioms FixedParts.peak
#print axioms FixedParts.unimodal_of_strong
#print axioms FixedParts.unimodal
#print axioms FixedParts.weighted_strong
#print axioms FixedParts.weighted_unimodal
#print axioms FixedParts.words_card
#print axioms FixedParts.words_spec
#print axioms FixedParts.fits_const
#print axioms FixedParts.compositions_spec
#print axioms FixedParts.cap_subset
#print axioms FixedParts.set_difference
#print axioms FixedParts.exact_card
#print axioms FixedParts.sum_coeff
#print axioms FixedParts.below_length
#print axioms FixedParts.coefficient
#print axioms FixedParts.exact_polynomial
#print axioms FixedParts.exact_compositions
#print axioms FixedParts.term_card
#print axioms FixedParts.fits_append
#print axioms FixedParts.marked_spec
#print axioms FixedParts.weighted_card
#print axioms FixedParts.difference
#print axioms FixedParts.li_shift
#print axioms FixedParts.li_compositions
#print axioms FixedParts.li_strong
#print axioms FixedParts.li_log_concave
#print axioms FixedParts.conjecture4_unimodal
#print axioms FixedParts.known_example

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Windows", "Compare", "LiftCaps", "Maximum", "Peak", "Parts", "PolynomialCount", "Marked", "Li"]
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
