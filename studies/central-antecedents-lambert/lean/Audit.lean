import Residue
import Lagrange
import Catalan
import Central
import Lambert
import Coefficients
import Classification
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import BarryResult
#print Barry.evalAt
#print Barry.rev
#print Barry.Inverse
#print Barry.jac
#print Barry.W
#print Barry.J
#print Barry.tree
#print Barry.divide
#print Barry.antecedent
#print Barry.cat
#print Barry.V
#print Barry.riordanEntry
#print Barry.g
#print Barry.ballot
#print Barry.central
#print Barry.primitive
#print Barry.integratingFactor
#print Barry.antecedentFor
#check Barry.change_of_variable
#check Barry.Inverse.diagonal
#check Barry.Inverse.lagrange
#check Barry.W_equation
#check Barry.W_unique
#check Barry.W_neg_ne
#check Barry.quotient_witness
#check Barry.cat_coeff
#check Barry.central_entry
#check Barry.ballot_coeff
#check Barry.printed_identity
#check Barry.printed_formula
#check Barry.zero_row
#check Barry.one_row
#check Barry.unit_classification
#check Barry.nonunit_classification
#check Barry.transfer
#check Barry.shifted_transfer
#check Barry.conjecture14
#check Barry.barry_unique
#check Barry.barry_classification
#print axioms Barry.has
#print axioms Barry.ev_add
#print axioms Barry.ev_mul
#print axioms Barry.ev_pow
#print axioms Barry.ev_one
#print axioms Barry.ev_neg
#print axioms Barry.ev_const
#print axioms Barry.ev_X
#print axioms Barry.ev_id
#print axioms Barry.ev_comp
#print axioms Barry.ev_cc
#print axioms Barry.ev_inv
#print axioms Barry.cc_XU
#print axioms Barry.derivative_XU
#print axioms Barry.residue_zero
#print axioms Barry.split_series
#print axioms Barry.change_of_variable
#print axioms Barry.linear_unit
#print axioms Barry.rev_inverse
#print axioms Barry.eq_rev
#print axioms Barry.mk_inverse
#print axioms Barry.chain
#print axioms Barry.Inverse.diagonal
#print axioms Barry.Inverse.lagrange
#print axioms Barry.exp_nz
#print axioms Barry.W_inverse
#print axioms Barry.W_equation
#print axioms Barry.W_unique
#print axioms Barry.negX_cc
#print axioms Barry.J_cc
#print axioms Barry.J_nz
#print axioms Barry.J_derivative
#print axioms Barry.J_jac
#print axioms Barry.tree_inverse
#print axioms Barry.W_neg
#print axioms Barry.W_neg_ne
#print axioms Barry.divide_eq
#print axioms Barry.quotient_witness
#print axioms Barry.antecedent_eq
#print axioms Barry.antecedent_cc
#print axioms Barry.lambert_diagonal
#print axioms Barry.cat_coeff
#print axioms Barry.cat_eq
#print axioms Barry.cat_cc
#print axioms Barry.cat_nz
#print axioms Barry.V_cc
#print axioms Barry.V_nz
#print axioms Barry.one_X_nz
#print axioms Barry.V_derivative
#print axioms Barry.V_jac
#print axioms Barry.cat_inv_cc
#print axioms Barry.V_ev
#print axioms Barry.cat_inverse
#print axioms Barry.central_entry
#print axioms Barry.catalan_diagonal
#print axioms Barry.binomial_coeff
#print axioms Barry.ballot_coeff
#print axioms Barry.ballot_identity
#print axioms Barry.printed_identity
#print axioms Barry.exceptional
#print axioms Barry.printed_formula
#print axioms Barry.zero_row
#print axioms Barry.one_row
#print axioms Barry.central_coeff
#print axioms Barry.central_cc
#print axioms Barry.inverse_central
#print axioms Barry.unit_parameters
#print axioms Barry.unit_ode
#print axioms Barry.derivative_zero
#print axioms Barry.jac_injective
#print axioms Barry.central_injective
#print axioms Barry.primitive_cc
#print axioms Barry.primitive_eq
#print axioms Barry.factor_cc
#print axioms Barry.factor_nz
#print axioms Barry.factor_jac
#print axioms Barry.antecedentFor_cc
#print axioms Barry.antecedentFor_central
#print axioms Barry.unit_classification
#print axioms Barry.geometric_of_nonunit
#print axioms Barry.nonunit_classification
#print axioms Barry.transfer
#print axioms Barry.shifted_transfer
#print axioms Barry.conjecture14
#print axioms Barry.barry_central
#print axioms Barry.barry_unique
#print axioms Barry.choose_two
#print axioms Barry.barry_not_geometric
#print axioms Barry.barry_nonzero
#print axioms Barry.barry_classification

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Residue", "Lagrange", "Catalan", "Central", "Lambert", "Coefficients", "Classification", "BarryResult"]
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
