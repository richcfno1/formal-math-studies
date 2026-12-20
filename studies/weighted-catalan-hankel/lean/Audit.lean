import Ballot
import Production
import Dual
import MatrixForm
import Continuant
import Pivot
import Weights
import Journal
import Normal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Ranks
open CatalanHankel

#print CatalanHankel.fib
#print CatalanHankel.coefficient
#print CatalanHankel.journalMatrix
#print CatalanHankel.target
#print CatalanHankel.seed
#print CatalanHankel.literal
#print CatalanHankel.weight
#print CatalanHankel.transform
#print CatalanHankel.ballot
#print CatalanHankel.hankel
#print CatalanHankel.tri
#print CatalanHankel.entry
#print CatalanHankel.diagT
#print CatalanHankel.U
#print CatalanHankel.arrow
#check CatalanHankel.identify
#check CatalanHankel.literal_conjecture
#check CatalanHankel.conjecture_three
#check CatalanHankel.singular
#check CatalanHankel.rank_journal
#check CatalanHankel.weighted_det
#check CatalanHankel.normal_form
#check CatalanHankel.rank_pattern
#print axioms CatalanHankel.edge
#print axioms CatalanHankel.outside
#print axioms CatalanHankel.step
#print axioms CatalanHankel.by_parts
#print axioms CatalanHankel.produce
#print axioms CatalanHankel.col_step
#print axioms CatalanHankel.col_low
#print axioms CatalanHankel.col_edge
#print axioms CatalanHankel.pref_zero
#print axioms CatalanHankel.pref_one
#print axioms CatalanHankel.pref_tail
#print axioms CatalanHankel.row_low
#print axioms CatalanHankel.row_edge
#print axioms CatalanHankel.row_zero
#print axioms CatalanHankel.row_tail
#print axioms CatalanHankel.dual_zero
#print axioms CatalanHankel.dual_one
#print axioms CatalanHankel.dual_two
#print axioms CatalanHankel.dual_tail
#print axioms CatalanHankel.flux
#print axioms CatalanHankel.pairing_hankel
#print axioms CatalanHankel.determinant_lower
#print axioms CatalanHankel.eval_range
#print axioms CatalanHankel.decompose
#print axioms CatalanHankel.short_pairing
#print axioms CatalanHankel.factorization
#print axioms CatalanHankel.determinant
#print axioms CatalanHankel.minor_zero
#print axioms CatalanHankel.skip_zero
#print axioms CatalanHankel.skip_col
#print axioms CatalanHankel.skip_det
#print axioms CatalanHankel.continuant
#print axioms CatalanHankel.flat
#print axioms CatalanHankel.moment_det
#print axioms CatalanHankel.scale_seed
#print axioms CatalanHankel.ratio
#print axioms CatalanHankel.weight_bridge
#print axioms CatalanHankel.literal_seed
#print axioms CatalanHankel.weighted_det
#print axioms CatalanHankel.initial
#print axioms CatalanHankel.identify
#print axioms CatalanHankel.fib_seed
#print axioms CatalanHankel.journal_formula
#print axioms CatalanHankel.target_closed
#print axioms CatalanHankel.conjecture_three
#print axioms CatalanHankel.literal_conjecture
#print axioms CatalanHankel.triple
#print axioms CatalanHankel.pattern
#print axioms CatalanHankel.singular
#print axioms CatalanHankel.display
#print axioms CatalanHankel.pivot_det
#print axioms CatalanHankel.core_rest
#print axioms CatalanHankel.arrow_det
#print axioms CatalanHankel.difference
#print axioms CatalanHankel.pivot_elimination
#print axioms CatalanHankel.tri_minor
#print axioms CatalanHankel.normal_form
#print axioms CatalanHankel.weighted_form
#print axioms CatalanHankel.diag_rank
#print axioms CatalanHankel.rank_formula
#print axioms CatalanHankel.rank_journal
#print axioms CatalanHankel.no_pair
#print axioms CatalanHankel.translate
#print axioms CatalanHankel.zero_pattern
#print axioms CatalanHankel.rank_pattern

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Ballot", "Production", "Dual", "MatrixForm", "Continuant", "Pivot", "Weights", "Journal", "Normal", "Ranks"]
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
