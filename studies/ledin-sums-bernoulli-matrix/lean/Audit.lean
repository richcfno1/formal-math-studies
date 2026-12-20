import Basis
import BernoulliRow
import Operator
import Appell
import Source
import Claims
import Reconstruct
import Matrix
import Integral
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Ledin

#print Ledin.a
#print Ledin.b
#print Ledin.powers
#print Ledin.P
#print Ledin.D
#print Ledin.inverse
#print Ledin.V
#print Ledin.U
#print Ledin.K
#print Ledin.numbers
#print Ledin.ledin
#print Ledin.f
#print Ledin.S
#print Ledin.Source
#print Ledin.C1
#print Ledin.C2
#print Ledin.C3
#print Ledin.C4
#print Ledin.C5
#print Ledin.B
#print Ledin.reconstruct
#print Ledin.I
#print Ledin.table
#print Ledin.result
#print Ledin.delta
#print Ledin.Integral
#print Ledin.Conjectures
#check Ledin.evaluates
#check Ledin.difference
#check Ledin.injective
#check Ledin.b_coeff
#check Ledin.row
#check Ledin.surjective
#check Ledin.v_rec
#check Ledin.u_rec
#check Ledin.coefficients
#check Ledin.degree
#check Ledin.expansion
#check Ledin.telescope
#check Ledin.representation
#check Ledin.exists_source
#check Ledin.unique
#check Ledin.first
#check Ledin.second
#check Ledin.third
#check Ledin.fourth
#check Ledin.fifth
#check Ledin.I_formula
#check Ledin.I_row
#check Ledin.bary
#check Ledin.product
#check Ledin.matrix_inverse
#check Ledin.left_product
#check Ledin.integer_rec
#check Ledin.integer_inverse
#check Ledin.identify
#check Ledin.journal
#check Ledin.integers
#check Ledin.inverse_entries
#print axioms Ledin.evaluates
#print axioms Ledin.eval_zero_P
#print axioms Ledin.eval_one_P
#print axioms Ledin.difference
#print axioms Ledin.apply_D
#print axioms Ledin.action
#print axioms Ledin.leading
#print axioms Ledin.injective
#print axioms Ledin.p_degree
#print axioms Ledin.top_a
#print axioms Ledin.next_a
#print axioms Ledin.shift_coeff
#print axioms Ledin.b_coeff
#print axioms Ledin.b_top
#print axioms Ledin.row
#print axioms Ledin.D_one
#print axioms Ledin.in_range
#print axioms Ledin.surjective
#print axioms Ledin.right_inv
#print axioms Ledin.left_inv
#print axioms Ledin.v_zero
#print axioms Ledin.u_zero
#print axioms Ledin.lin
#print axioms Ledin.v_rec
#print axioms Ledin.u_rec
#print axioms Ledin.deriv
#print axioms Ledin.v_deriv
#print axioms Ledin.u_deriv
#print axioms Ledin.identity
#print axioms Ledin.coefficients
#print axioms Ledin.degree
#print axioms Ledin.sign_cancel
#print axioms Ledin.expansion
#print axioms Ledin.appU
#print axioms Ledin.appV
#print axioms Ledin.telescope
#print axioms Ledin.representation
#print axioms Ledin.exists_source
#print axioms Ledin.last
#print axioms Ledin.unique
#print axioms Ledin.first
#print axioms Ledin.second
#print axioms Ledin.third
#print axioms Ledin.at_zero
#print axioms Ledin.signed
#print axioms Ledin.fourth
#print axioms Ledin.fifth
#print axioms Ledin.I_formula
#print axioms Ledin.I_zero
#print axioms Ledin.I_next
#print axioms Ledin.I_col
#print axioms Ledin.I_row
#print axioms Ledin.bary
#print axioms Ledin.upper
#print axioms Ledin.product
#print axioms Ledin.matrix_inverse
#print axioms Ledin.left_product
#print axioms Ledin.powers_action
#print axioms Ledin.integer_rec
#print axioms Ledin.value_integral
#print axioms Ledin.integer_inverse
#print axioms Ledin.identify
#print axioms Ledin.journal
#print axioms Ledin.integers
#print axioms Ledin.inverse_entries

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "BernoulliRow", "Operator", "Appell", "Source", "Claims", "Reconstruct", "Matrix", "Integral", "Journal"]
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
