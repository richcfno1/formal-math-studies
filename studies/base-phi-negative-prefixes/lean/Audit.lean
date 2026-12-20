import Lattice
import Head
import Tail
import Trace
import Coverage
import Blocks
import Replay
import Param
import Lucas
import Fibonacci
import Arms
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Dekking
#print Phi.Twin
#print Phi.Head
#print Phi.Head0
#print Phi.digit
#print Phi.shift
#print Phi.Ends
#print Phi.Expansion
#print Phi.Legal
#print Phi.Starts
#print Phi.value
#print Phi.L
#print Phi.S
#print Phi.width
#print Phi.digits
#print Phi.startsLow
#print Phi.base
#print Phi.core
#print Phi.central
#print Phi.gaps
#print Phi.lucas
#print Phi.F
#print Phi.G
#print Phi.H
#print Phi.block
#print Phi.Fixed
#print Phi.Diffs
#print Phi.Family
#print Phi.V
#print Phi.trident
#print Phi.Occ
#print Phi.PosOcc
#print Phi.conjecture
#check Phi.head_iff
#check Phi.head0_iff
#check Phi.twin_ends
#check Phi.trace_criterion
#check Phi.unique_tail
#check Phi.legal_of_starts
#check Phi.cylinder
#check Phi.starts_iff
#check Phi.replay
#check Phi.finite_iff
#check Phi.word_replay
#check Phi.mate_bound
#check Phi.location
#check Phi.pin_formula
#check Phi.core_formula
#check Phi.core_zero
#check Phi.fibonacci_fixed
#check Phi.fibonacci_unique
#check Phi.central_diff
#check Phi.central_criterion
#check Phi.single
#check Phi.triple
#check Phi.classification
#check Phi.dekking
#check Phi.positive_dekking
#check Phi.scope
#check Phi.empty_word
#print axioms Phi.tau_pos
#print axioms Phi.tau_lt
#print axioms Phi.sum_id
#print axioms Phi.tau_phi
#print axioms Phi.phi_tau
#print axioms Phi.tau_sq
#print axioms Phi.tau_hi
#print axioms Phi.tau_lo
#print axioms Phi.Twin.int
#print axioms Phi.Twin.zero
#print axioms Phi.Twin.one
#print axioms Phi.Twin.phi
#print axioms Phi.Twin.tau
#print axioms Phi.Twin.symm
#print axioms Phi.Twin.add
#print axioms Phi.Twin.sub
#print axioms Phi.Twin.mul
#print axioms Phi.Twin.pow
#print axioms Phi.Twin.eq_zero
#print axioms Phi.Twin.unique
#print axioms Phi.Twin.trace
#print axioms Phi.frac_twin
#print axioms Phi.frac_bounds
#print axioms Phi.frac_strict
#print axioms Phi.Twin.frac
#print axioms Phi.frac_neg
#print axioms Phi.frac_pos
#print axioms Phi.Twin.dichotomy
#print axioms Phi.Head.bounds
#print axioms Phi.one_le_of_bounds
#print axioms Phi.head_desc
#print axioms Phi.head_iff
#print axioms Phi.head0_iff
#print axioms Phi.shift_low
#print axioms Phi.shift_high
#print axioms Phi.shift_forced
#print axioms Phi.shift_bounds
#print axioms Phi.Ends.back
#print axioms Phi.Ends.twin
#print axioms Phi.ends_desc
#print axioms Phi.twin_ends
#print axioms Phi.Twin.tr_eq
#print axioms Phi.Expansion.info
#print axioms Phi.trace_criterion
#print axioms Phi.Expansion.not_lt
#print axioms Phi.Expansion.unique
#print axioms Phi.unit_only
#print axioms Phi.Expansion.next
#print axioms Phi.expansion_exists
#print axioms Phi.unique_tail
#print axioms Phi.width_low
#print axioms Phi.width_high
#print axioms Phi.value_twin
#print axioms Phi.low_bit
#print axioms Phi.high_bit
#print axioms Phi.legal_of_starts
#print axioms Phi.low_inv
#print axioms Phi.high_inv
#print axioms Phi.low_back
#print axioms Phi.high_back
#print axioms Phi.place_low
#print axioms Phi.place_high
#print axioms Phi.place_last
#print axioms Phi.cylinder
#print axioms Phi.starts_iff
#print axioms Phi.replay
#print axioms Phi.finite_iff
#print axioms Phi.word_replay
#print axioms Phi.padded_zero
#print axioms Phi.empty_tail
#print axioms Phi.width_pos
#print axioms Phi.mate_bound
#print axioms Phi.starts_low_iff
#print axioms Phi.place_twin
#print axioms Phi.unplace
#print axioms Phi.sign_bound
#print axioms Phi.interior
#print axioms Phi.indices
#print axioms Phi.location
#print axioms Phi.lucas_pos
#print axioms Phi.lucas_three
#print axioms Phi.lucas_trace
#print axioms Phi.signed_trace
#print axioms Phi.pin_formula
#print axioms Phi.beat_neg
#print axioms Phi.core_formula
#print axioms Phi.beat_zero
#print axioms Phi.core_zero
#print axioms Phi.beat_bounds
#print axioms Phi.beat_next
#print axioms Phi.block_eq
#print axioms Phi.block_bounds
#print axioms Phi.start_block
#print axioms Phi.fibonacci_fixed
#print axioms Phi.block_large
#print axioms Phi.locate
#print axioms Phi.fibonacci_unique
#print axioms Phi.core_diff
#print axioms Phi.Diffs.pre
#print axioms Phi.central_diff
#print axioms Phi.central_family
#print axioms Phi.Diffs.step_bound
#print axioms Phi.Diffs.increasing
#print axioms Phi.Diffs.disjoint
#print axioms Phi.arm_zero
#print axioms Phi.arm_pre
#print axioms Phi.central_criterion
#print axioms Phi.single
#print axioms Phi.triple
#print axioms Phi.arm_V
#print axioms Phi.gaps_family
#print axioms Phi.classification
#print axioms Phi.dekking
#print axioms Phi.positive_domain
#print axioms Phi.positive_dekking
#print axioms Phi.V_nonempty
#print axioms Phi.occ_legal
#print axioms Phi.scope
#print axioms Phi.empty_word

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Lattice", "Head", "Tail", "Trace", "Coverage", "Blocks", "Replay", "Param", "Lucas", "Fibonacci", "Arms", "Dekking"]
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
