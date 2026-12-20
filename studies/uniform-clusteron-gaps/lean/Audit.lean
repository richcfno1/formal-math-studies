import Board
import Moves
import Rooms
import Termination
import Final
import Law
import Spectral
import Block
import Harmonic
import Mixture
import RatSpace
import Denominators
import Proper
import Vanishing
import Tails
import Bridge
import Potential
import Independent
import Uniform
import Separation
import Interpolation
import RationalFormula
import Coefficients
import ExactLaw
import RunLaw
import Policy
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
#print Clusteron.State
#print Clusteron.Valid
#print Clusteron.Resolvent
#print Clusteron.Den
#print Clusteron.flat
#print Clusteron.room
#print Clusteron.key
#print Clusteron.choices
#print Clusteron.move
#print Clusteron.block
#print Clusteron.occupied
#print Clusteron.score
#print Clusteron.cut
#print Clusteron.depth
#print Clusteron.Shadow
#print Clusteron.law
#print Clusteron.chance
#print Clusteron.potential
#print Clusteron.kernel
#print Clusteron.mix
#print Clusteron.factor
#print Clusteron.lin
#print Clusteron.w
#print Clusteron.atom
#print Clusteron.A
#print Clusteron.Tiny
#print Clusteron.Near
#print Clusteron.posTail
#print Clusteron.negTail
#print Clusteron.V
#print Clusteron.basisPoly
#print Clusteron.column
#print Clusteron.normFactor
#print Clusteron.weight
#print Clusteron.nodePoly
#print Clusteron.interp
#print Clusteron.pointRatio
#print Clusteron.piece
#print Clusteron.powers
#print Clusteron.jointFormula
#print Clusteron.inRun
#print Clusteron.Balanced
#print Clusteron.UniformRule
#check Clusteron.flat_rooms
#check Clusteron.room_order
#check Clusteron.choice_iff
#check Clusteron.physical
#check Clusteron.valid_flat
#check Clusteron.valid_move
#check Clusteron.termination
#check Clusteron.terminal_shape
#check Clusteron.shadow_iff
#check Clusteron.law.eq_def
#check Clusteron.law_final
#check Clusteron.law_step
#check Clusteron.chance_total
#check Clusteron.chance_nonneg
#check Clusteron.chance_final
#check Clusteron.chance_step
#check Clusteron.uniform_exists
#check Clusteron.conjecture_7_1
#check Clusteron.journal
#check Clusteron.exact_law
#check Clusteron.run_law
#check Clusteron.extension
#print axioms Clusteron.valid_flat
#print axioms Clusteron.choice_iff
#print axioms Clusteron.room_order
#print axioms Clusteron.block_bounds
#print axioms Clusteron.cut_block
#print axioms Clusteron.delta_bound
#print axioms Clusteron.move_bounds
#print axioms Clusteron.move_ordered
#print axioms Clusteron.move_drop
#print axioms Clusteron.valid_move
#print axioms Clusteron.move_block
#print axioms Clusteron.room_key
#print axioms Clusteron.before_run
#print axioms Clusteron.after_run
#print axioms Clusteron.outside_run
#print axioms Clusteron.new_room
#print axioms Clusteron.occupied_inside
#print axioms Clusteron.occupied_shifted
#print axioms Clusteron.physical
#print axioms Clusteron.score_agree
#print axioms Clusteron.score_drop
#print axioms Clusteron.termination
#print axioms Clusteron.no_moves
#print axioms Clusteron.terminal_shape
#print axioms Clusteron.shadow_iff
#print axioms Clusteron.law_final
#print axioms Clusteron.law_step
#print axioms Clusteron.chance_final
#print axioms Clusteron.chance_step
#print axioms Clusteron.valid_induction
#print axioms Clusteron.chance_nonneg
#print axioms Clusteron.chance_total
#print axioms Clusteron.chance_unique
#print axioms Clusteron.final_value
#print axioms Clusteron.left_shift
#print axioms Clusteron.right_shift
#print axioms Clusteron.potential_move
#print axioms Clusteron.run_sum
#print axioms Clusteron.run_mean
#print axioms Clusteron.harmonic
#print axioms Clusteron.mix_final
#print axioms Clusteron.mix_step
#print axioms Clusteron.mixture
#print axioms Clusteron.mix_add
#print axioms Clusteron.mix_sum
#print axioms Clusteron.mix_congr
#print axioms Clusteron.mix_marginal
#print axioms Clusteron.embed_inj
#print axioms Clusteron.embed_ne
#print axioms Clusteron.factor_ne
#print axioms Clusteron.lin_ne
#print axioms Clusteron.embed_C
#print axioms Clusteron.lin_sub
#print axioms Clusteron.lin_shift
#print axioms Clusteron.resolvent
#print axioms Clusteron.flat_resolution
#print axioms Clusteron.A_diff
#print axioms Clusteron.den_ne
#print axioms Clusteron.factor_coprime
#print axioms Clusteron.den_coprime
#print axioms Clusteron.separation
#print axioms Clusteron.tiny_zero
#print axioms Clusteron.tiny_recip
#print axioms Clusteron.tiny_add
#print axioms Clusteron.tiny_mul
#print axioms Clusteron.tiny_scale
#print axioms Clusteron.tiny_neg
#print axioms Clusteron.tiny_finset
#print axioms Clusteron.near_one
#print axioms Clusteron.near_mul
#print axioms Clusteron.near_times
#print axioms Clusteron.near_pow
#print axioms Clusteron.near_product
#print axioms Clusteron.ratio_near
#print axioms Clusteron.A_near
#print axioms Clusteron.atom_pos
#print axioms Clusteron.atom_neg
#print axioms Clusteron.join_tails
#print axioms Clusteron.tail_diff
#print axioms Clusteron.tiny_mix
#print axioms Clusteron.tiny_pos
#print axioms Clusteron.tiny_negTail
#print axioms Clusteron.bridge_sum
#print axioms Clusteron.V_neg
#print axioms Clusteron.V_diff
#print axioms Clusteron.V_closed
#print axioms Clusteron.simple_sum
#print axioms Clusteron.basis_independent
#print axioms Clusteron.clear_term
#print axioms Clusteron.atom_independent
#print axioms Clusteron.collapsed
#print axioms Clusteron.conjecture_7_1
#print axioms Clusteron.zero_column
#print axioms Clusteron.joint_independent
#print axioms Clusteron.norm_ne
#print axioms Clusteron.node_at
#print axioms Clusteron.node_away
#print axioms Clusteron.interp_at
#print axioms Clusteron.interp_degree
#print axioms Clusteron.interpolation
#print axioms Clusteron.node_div
#print axioms Clusteron.partial_fractions
#print axioms Clusteron.ratio_repr
#print axioms Clusteron.ratio_diff
#print axioms Clusteron.ratio_term
#print axioms Clusteron.piece_step
#print axioms Clusteron.piece_self
#print axioms Clusteron.formula_column
#print axioms Clusteron.cumulative
#print axioms Clusteron.formula_resolution
#print axioms Clusteron.terminal_resolution
#print axioms Clusteron.exact_law
#print axioms Clusteron.valid_resolution
#print axioms Clusteron.fixed_run
#print axioms Clusteron.column_sum
#print axioms Clusteron.run_law
#print axioms Clusteron.run_chance
#print axioms Clusteron.chance_weighted
#print axioms Clusteron.balanced_unique
#print axioms Clusteron.flat_rooms
#print axioms Clusteron.uniform_exists
#print axioms Clusteron.journal
#print axioms Clusteron.extension

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Board", "Moves", "Rooms", "Termination", "Final", "Law", "Spectral", "Block", "Harmonic", "Mixture", "RatSpace", "Denominators", "Proper", "Vanishing", "Tails", "Bridge", "Potential", "Independent", "Uniform", "Separation", "Interpolation", "RationalFormula", "Coefficients", "ExactLaw", "RunLaw", "Policy", "Journal"]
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
