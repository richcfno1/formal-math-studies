import Factors
import Rows
import Collapse
import EulerTail
import Ferrers
import Gap
import Conjecture
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Fibres
#print ColumnHooks.U
#print ColumnHooks.E
#print ColumnHooks.poch
#print ColumnHooks.P
#print ColumnHooks.B
#print ColumnHooks.mix
#print ColumnHooks.segment
#print ColumnHooks.G
#print ColumnHooks.T
#print ColumnHooks.L
#print ColumnHooks.parts
#print ColumnHooks.shifted
#print ColumnHooks.hooks
#print ColumnHooks.column
#print ColumnHooks.difference
#print ColumnHooks.Hook
#print ColumnHooks.Mark
#print ColumnHooks.eraseHook
#print ColumnHooks.score
#print ColumnHooks.insertHook
#print ColumnHooks.missing
#check ColumnHooks.U_E
#check ColumnHooks.poch_inv
#check ColumnHooks.B_step
#check ColumnHooks.mix_eval
#check ColumnHooks.T_expand
#check ColumnHooks.segment_stable
#check ColumnHooks.G_cut
#check ColumnHooks.gap_factor
#check ColumnHooks.column_eq
#check ColumnHooks.difference_factor
#check ColumnHooks.all_columns
#check ColumnHooks.conjecture_one
#check ColumnHooks.optimal_shift
#check ColumnHooks.hook_shape
#check ColumnHooks.mark_shape
#check ColumnHooks.erase_injective
#check ColumnHooks.image_iff
#check ColumnHooks.missing_count
#check ColumnHooks.missing_iff
#print axioms ColumnHooks.U_E
#print axioms ColumnHooks.U_cancel
#print axioms ColumnHooks.P_zero
#print axioms ColumnHooks.poch_zero
#print axioms ColumnHooks.B_zero
#print axioms ColumnHooks.P_succ
#print axioms ColumnHooks.poch_succ
#print axioms ColumnHooks.poch_head
#print axioms ColumnHooks.UP
#print axioms ColumnHooks.poch_inv
#print axioms ColumnHooks.UB
#print axioms ColumnHooks.B_step
#print axioms ColumnHooks.split_U
#print axioms ColumnHooks.mix_step
#print axioms ColumnHooks.mix_eval
#print axioms ColumnHooks.T_zero
#print axioms ColumnHooks.T_succ
#print axioms ColumnHooks.T_expand
#print axioms ColumnHooks.Good.mul
#print axioms ColumnHooks.Good.full_mul
#print axioms ColumnHooks.Full.good
#print axioms ColumnHooks.E_good
#print axioms ColumnHooks.E_one
#print axioms ColumnHooks.P_good
#print axioms ColumnHooks.P_full
#print axioms ColumnHooks.segment_last
#print axioms ColumnHooks.segment_good
#print axioms ColumnHooks.G_good
#print axioms ColumnHooks.segment_stable
#print axioms ColumnHooks.segment_mul
#print axioms ColumnHooks.G_split
#print axioms ColumnHooks.G_head
#print axioms ColumnHooks.G_cut
#print axioms ColumnHooks.G_full
#print axioms ColumnHooks.E_step
#print axioms ColumnHooks.P_step
#print axioms ColumnHooks.residual
#print axioms ColumnHooks.L_good
#print axioms ColumnHooks.tail_full
#print axioms ColumnHooks.gap_factor
#print axioms ColumnHooks.coeff_support
#print axioms ColumnHooks.sharp_stability
#print axioms ColumnHooks.column_eq
#print axioms ColumnHooks.G_skip
#print axioms ColumnHooks.parts_gap
#print axioms ColumnHooks.difference_factor
#print axioms ColumnHooks.all_columns
#print axioms ColumnHooks.strict_iff
#print axioms ColumnHooks.conjecture_one
#print axioms ColumnHooks.optimal_shift
#print axioms ColumnHooks.mem_high
#print axioms ColumnHooks.mem_low
#print axioms ColumnHooks.cut
#print axioms ColumnHooks.split_cut
#print axioms ColumnHooks.length_low
#print axioms ColumnHooks.sum_succ
#print axioms ColumnHooks.restore
#print axioms ColumnHooks.hook_shape
#print axioms ColumnHooks.mark_shape
#print axioms ColumnHooks.strip_bounds
#print axioms ColumnHooks.strip_restore
#print axioms ColumnHooks.recover_cut
#print axioms ColumnHooks.score_strict
#print axioms ColumnHooks.score_erase
#print axioms ColumnHooks.erase_injective
#print axioms ColumnHooks.raise_cut
#print axioms ColumnHooks.erase_insert
#print axioms ColumnHooks.image_iff
#print axioms ColumnHooks.score_eventually
#print axioms ColumnHooks.missing_count
#print axioms ColumnHooks.missing_iff

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Factors", "Rows", "Collapse", "EulerTail", "Ferrers", "Gap", "Conjecture", "Fibres"]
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
