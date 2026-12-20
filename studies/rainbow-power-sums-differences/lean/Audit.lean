import Numbers
import Plateau
import Folding
import PathCap
import Words
import Snoc
import Fresh
import Count
import Affine
import Ansaldi
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Extremal
#print Rainbow.Repeat
#print Rainbow.Free
#print Rainbow.Forces
#print Rainbow.rb
#print Rainbow.pulse
#print Rainbow.minus
#print Rainbow.plus
#print Rainbow.Mirror
#print Rainbow.Avoid
#print Rainbow.last
#print Rainbow.foldIndex
#print Rainbow.Allowed
#print Rainbow.cap
#print Rainbow.stripe
#print Rainbow.Word
#print Rainbow.A
#print Rainbow.B
#print Rainbow.Colourings
#print Rainbow.totals
#print Rainbow.Exact
#print Rainbow.shiftPlus
#print Rainbow.shiftMinus
#print Rainbow.powerMinus
#print Rainbow.powerPlus
#print Rainbow.conjecture
#check Rainbow.rb_of_extremal
#check Rainbow.rb_minus
#check Rainbow.plus_iff
#check Rainbow.path_form
#check Rainbow.cap_bound
#check Rainbow.rb_plus
#check Rainbow.liftWord_bijective
#check Rainbow.step_closed
#check Rainbow.step_open
#check Rainbow.totals_correct
#check Rainbow.enumerate
#check Rainbow.affine_numbers
#check Rainbow.affine_count
#check Rainbow.power_numbers
#check Rainbow.power_count
#check Rainbow.scaled
#check Rainbow.strict
#check Rainbow.seven
#check Rainbow.refutation
#check Rainbow.unbounded
#check Rainbow.top_even
#check Rainbow.top_odd
#check Rainbow.top_sum
#check Rainbow.extremal
#check Rainbow.extremal_power
#print axioms Rainbow.forces_large
#print axioms Rainbow.Repeat.map
#print axioms Rainbow.Free.map
#print axioms Rainbow.coarsen
#print axioms Rainbow.rb_of_extremal
#print axioms Rainbow.rb_transport
#print axioms Rainbow.third
#print axioms Rainbow.Repeat.force
#print axioms Rainbow.pulse_zero
#print axioms Rainbow.pulse_nonzero
#print axioms Rainbow.one_zero
#print axioms Rainbow.rigid
#print axioms Rainbow.minus_constant
#print axioms Rainbow.two_free
#print axioms Rainbow.rb_minus
#print axioms Rainbow.free_plus
#print axioms Rainbow.plus_iff
#print axioms Rainbow.fold_zero
#print axioms Rainbow.fold_mirror
#print axioms Rainbow.Mirror.fold
#print axioms Rainbow.Avoid.steps
#print axioms Rainbow.Repeat.flip
#print axioms Rainbow.Allowed.close
#print axioms Rainbow.fold_sum
#print axioms Rainbow.fold_le
#print axioms Rainbow.fold_neg
#print axioms Rainbow.fold_edge
#print axioms Rainbow.Mirror.covers
#print axioms Rainbow.Covers.fold
#print axioms Rainbow.Allowed.fold
#print axioms Rainbow.path_form
#print axioms Rainbow.representatives
#print axioms Rainbow.cap_bound
#print axioms Rainbow.stripe_zero
#print axioms Rainbow.stripe_allowed
#print axioms Rainbow.stripe_covers
#print axioms Rainbow.plus_forces
#print axioms Rainbow.rb_plus
#print axioms Rainbow.Word.ext
#print axioms Rainbow.word_count
#print axioms Rainbow.unrestricted_get
#print axioms Rainbow.liftWord_bijective
#print axioms Rainbow.count_plus
#print axioms Rainbow.initial_open
#print axioms Rainbow.no_colours
#print axioms Rainbow.no_open
#print axioms Rainbow.initial_closed
#print axioms Rainbow.snoc_old
#print axioms Rainbow.snoc_end
#print axioms Rainbow.snoc_eq
#print axioms Rainbow.snoc_injective
#print axioms Rainbow.snoc_last_eq
#print axioms Rainbow.prefix_old
#print axioms Rainbow.prefix_full
#print axioms Rainbow.close_bijective
#print axioms Rainbow.step_closed
#print axioms Rainbow.fresh_injective
#print axioms Rainbow.restart_injective
#print axioms Rainbow.extend_injective
#print axioms Rainbow.fresh_new
#print axioms Rainbow.restart_old
#print axioms Rainbow.extend_old
#print axioms Rainbow.restart_ne_extend
#print axioms Rainbow.new_is_fresh
#print axioms Rainbow.branch_injective
#print axioms Rainbow.branch_surjective
#print axioms Rainbow.step_open
#print axioms Rainbow.totals_correct
#print axioms Rainbow.enumerate
#print axioms Rainbow.affine_value
#print axioms Rainbow.affine_pulse
#print axioms Rainbow.shiftPlus_iff
#print axioms Rainbow.shiftMinus_iff
#print axioms Rainbow.affine_numbers
#print axioms Rainbow.affine_count
#print axioms Rainbow.power_pulse
#print axioms Rainbow.power_eq
#print axioms Rainbow.power_numbers
#print axioms Rainbow.power_count
#print axioms Rainbow.scaled
#print axioms Rainbow.strict
#print axioms Rainbow.seven
#print axioms Rainbow.refutation
#print axioms Rainbow.unbounded
#print axioms Rainbow.too_many
#print axioms Rainbow.top_even
#print axioms Rainbow.top_odd
#print axioms Rainbow.top_sum
#print axioms Rainbow.extremal
#print axioms Rainbow.extremal_power

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Numbers", "Plateau", "Folding", "PathCap", "Words", "Snoc", "Fresh", "Count", "Affine", "Ansaldi", "Extremal"]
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
