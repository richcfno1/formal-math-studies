import Nodes
import Signs
import Euler
import Compare
import Merge
import Chains
import Rows
import Partitions
import Deletion
import Counting
import Polynomial
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import LahResult
#print Lah.factors
#print Lah.Nodes
#print Lah.Roots
#print Lah.E
#print Lah.Shifts
#print Lah.ratio
#print Lah.chain
#print Lah.row
#print Lah.Parameters
#print Lah.Tuple
#print Lah.cut
#print Lah.appendLeader
#print Lah.insertMember
#print Lah.Stage
#print Lah.Legal
#print Lah.Family
#print Lah.number
#print Lah.lahPolynomial
#print Lah.lahParam
#print Lah.normalized
#check Lah.Roots.shift
#check Lah.compare_shift
#check Lah.merge
#check Lah.propagation
#check Lah.row_coeff
#check Lah.interlacing
#check Lah.initial
#check Lah.finite_family
#check Lah.recurrence
#check Lah.formula28
#check Lah.multiplicities
#check Lah.strict_interlacing
#check Lah.conjecture10
#print axioms Lah.Nodes.neg
#print axioms Lah.Nodes.mono
#print axioms Lah.Nodes.ne
#print axioms Lah.factors_degree
#print axioms Lah.Roots.degree
#print axioms Lah.Roots.eval
#print axioms Lah.factors_zero
#print axioms Lah.Roots.zero
#print axioms Lah.Roots.nonzero
#print axioms Lah.recover
#print axioms Lah.between
#print axioms Lah.product_sign
#print axioms Lah.Roots.sign
#print axioms Lah.Roots.mid_sign
#print axioms Lah.Roots.mid_ne
#print axioms Lah.Roots.diff_sign
#print axioms Lah.bracket
#print axioms Lah.E_coeff
#print axioms Lah.E_degree
#print axioms Lah.E_zero
#print axioms Lah.Roots.E_root
#print axioms Lah.Roots.E_between
#print axioms Lah.locate
#print axioms Lah.Roots.shift
#print axioms Lah.Roots.ratio_mul
#print axioms Lah.Roots.ratio_zero
#print axioms Lah.Roots.ratio_pos
#print axioms Lah.term_le
#print axioms Lah.ratio_lt
#print axioms Lah.compare_shift
#print axioms Lah.far_left
#print axioms Lah.upper_sign
#print axioms Lah.lower_sign
#print axioms Lah.locate_sum
#print axioms Lah.merge
#print axioms Lah.chain_run
#print axioms Lah.chain_le
#print axioms Lah.Roots.unique
#print axioms Lah.Roots.scale
#print axioms Lah.propagation
#print axioms Lah.chain_coeff
#print axioms Lah.row_coeff
#print axioms Lah.roots_one
#print axioms Lah.Parameters.invariant
#print axioms Lah.interlacing
#print axioms Lah.cut_zero
#print axioms Lah.cut_cut
#print axioms Lah.bounded_iff
#print axioms Lah.stage_restrict
#print axioms Lah.filter_insert
#print axioms Lah.cut_append
#print axioms Lah.cut_insert
#print axioms Lah.full_append
#print axioms Lah.full_insert
#print axioms Lah.Legal.append
#print axioms Lah.Legal.insert
#print axioms Lah.Legal.restrict
#print axioms Lah.Legal.minLen
#print axioms Lah.Legal.zero_impossible
#print axioms Lah.zero_blocks
#print axioms Lah.singles_legal
#print axioms Lah.Legal.start
#print axioms Lah.initial
#print axioms Lah.inserted_le
#print axioms Lah.insert_unique
#print axioms Lah.incompatible
#print axioms Lah.put_inj
#print axioms Lah.put_surj
#print axioms Lah.finite_family
#print axioms Lah.recurrence
#print axioms Lah.lah_parameters
#print axioms Lah.normalized_degree
#print axioms Lah.normalized_coeff
#print axioms Lah.shifted_coeff
#print axioms Lah.coefficient
#print axioms Lah.normalized_ne
#print axioms Lah.formula28
#print axioms Lah.Roots.complex
#print axioms Lah.Roots.simple
#print axioms Lah.zero_power
#print axioms Lah.multiplicities
#print axioms Lah.strict_interlacing
#print axioms Lah.conjecture10

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Nodes", "Signs", "Euler", "Compare", "Merge", "Chains", "Rows", "Partitions", "Deletion", "Counting", "Polynomial", "LahResult"]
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
