import Cone
import Inversion
import Filter
import ConeSum
import Dyadic
import Clearing
import Integral
import Mirror
import Difference
import Degree
import Poles
import Leafed
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Unreduced
#print Leaf.row
#print Leaf.Points
#print Leaf.entries
#print Leaf.mass
#print Leaf.moment
#print Leaf.Vectors
#print Leaf.series
#print Leaf.bin
#print Leaf.T
#print Leaf.B
#print Leaf.Q
#print Leaf.S
#print Leaf.D
#print Leaf.numerator
#print Leaf.span
#print Leaf.defect
#print Leaf.poly
#print Leaf.Represents
#print Leaf.diff
#print Leaf.printed
#print Leaf.Claim
#print Leaf.Conjecture71
#print Leaf.V
#print Leaf.full
#check Leaf.recover
#check Leaf.closure
#check Leaf.weight
#check Leaf.injective
#check Leaf.surjective
#check Leaf.geometric
#check Leaf.filter_sum
#check Leaf.term_sum
#check Leaf.vectors_sum
#check Leaf.molien
#check Leaf.even_bin
#check Leaf.odd_bin
#check Leaf.D_step
#check Leaf.clearFactor
#check Leaf.precision
#check Leaf.integral_average
#check Leaf.average_eval
#check Leaf.evaluates
#check Leaf.Q_sign
#check Leaf.corrected
#check Leaf.span_bound
#check Leaf.top
#check Leaf.next
#check Leaf.exact_degree
#check Leaf.defect_coeff
#check Leaf.corrected_defect
#check Leaf.pole_iff
#check Leaf.no_cancel
#check Leaf.represents
#check Leaf.unique
#check Leaf.degree_complex
#check Leaf.true_relation
#check Leaf.printed_linear
#check Leaf.actual_linear
#check Leaf.refuted
#check Leaf.conjecture
#check Leaf.V_relation
#check Leaf.full_defect
#check Leaf.full_evaluation
#print axioms Leaf.entries_row
#print axioms Leaf.zero
#print axioms Leaf.end_value
#print axioms Leaf.slope
#print axioms Leaf.last
#print axioms Leaf.inside
#print axioms Leaf.origin
#print axioms Leaf.recover
#print axioms Leaf.closure
#print axioms Leaf.weight
#print axioms Leaf.injective
#print axioms Leaf.surjective
#print axioms Leaf.geometric
#print axioms Leaf.filter_sum
#print axioms Leaf.term_sum
#print axioms Leaf.term_eq
#print axioms Leaf.vectors_sum
#print axioms Leaf.molien
#print axioms Leaf.nz_bin
#print axioms Leaf.even_root
#print axioms Leaf.half_turn
#print axioms Leaf.sum_double
#print axioms Leaf.even_bin
#print axioms Leaf.odd_bin
#print axioms Leaf.T_zero
#print axioms Leaf.T_step
#print axioms Leaf.D_step
#print axioms Leaf.Q_even
#print axioms Leaf.Q_odd
#print axioms Leaf.clearFactor
#print axioms Leaf.S_step
#print axioms Leaf.congr_power
#print axioms Leaf.precision
#print axioms Leaf.integral_average
#print axioms Leaf.numerator_spec
#print axioms Leaf.average_eval
#print axioms Leaf.evaluates
#print axioms Leaf.span_closed
#print axioms Leaf.span_pos
#print axioms Leaf.turn
#print axioms Leaf.minus
#print axioms Leaf.plus
#print axioms Leaf.squared
#print axioms Leaf.T_sign
#print axioms Leaf.Q_sign
#print axioms Leaf.Q_even_mirror
#print axioms Leaf.reflAdd_apply
#print axioms Leaf.average
#print axioms Leaf.span_bound
#print axioms Leaf.mirror_average
#print axioms Leaf.corrected
#print axioms Leaf.T_unit
#print axioms Leaf.Q_unit
#print axioms Leaf.scaled_coeff
#print axioms Leaf.num_unit
#print axioms Leaf.product_first
#print axioms Leaf.square_first
#print axioms Leaf.B_const
#print axioms Leaf.T_first
#print axioms Leaf.Q_first
#print axioms Leaf.first_step
#print axioms Leaf.num_initial
#print axioms Leaf.first
#print axioms Leaf.top
#print axioms Leaf.next
#print axioms Leaf.exact_degree
#print axioms Leaf.defect_coeff
#print axioms Leaf.corrected_defect
#print axioms Leaf.T_root
#print axioms Leaf.pole_iff
#print axioms Leaf.surviving
#print axioms Leaf.no_cancel
#print axioms Leaf.disk
#print axioms Leaf.represents
#print axioms Leaf.unique
#print axioms Leaf.degree_complex
#print axioms Leaf.true_relation
#print axioms Leaf.printed_linear
#print axioms Leaf.actual_linear
#print axioms Leaf.refuted
#print axioms Leaf.conjecture
#print axioms Leaf.Reciprocal.mul
#print axioms Leaf.Reciprocal.pow
#print axioms Leaf.V_reciprocal
#print axioms Leaf.V_relation
#print axioms Leaf.full_defect
#print axioms Leaf.full_evaluation

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Cone", "Inversion", "Filter", "ConeSum", "Dyadic", "Clearing", "Integral", "Mirror", "Difference", "Degree", "Poles", "Leafed", "Unreduced"]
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
