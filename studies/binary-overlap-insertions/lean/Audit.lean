import BinaryWord
import Move
import Boundary
import Enumerator
import Ranking
import Scan
import Certificate
import LocalRules
import Potential
import Termination
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Question
#print Overlap.Word
#print Overlap.block
#print Overlap.Free
#print Overlap.headOK
#print Overlap.check
#print Overlap.ins
#print Overlap.Greedy
#print Overlap.Step
#print Overlap.forced
#print Overlap.starts
#print Overlap.code
#print Overlap.rank
#print Overlap.rule
#print Overlap.row
#print Overlap.scan
#print Overlap.front
#print Overlap.ends
#print Overlap.potential
#print Overlap.Run
#print Overlap.Infinite
#print Overlap.Stopped
#print Overlap.terminal
#print Overlap.standard
#check Overlap.check_spec
#check Overlap.greedy_step
#check Overlap.copy_inside
#check Overlap.forced_free
#check Overlap.words_complete
#check Overlap.words_sound
#check Overlap.certificate
#check Overlap.interior_certificate
#check Overlap.near_end
#check Overlap.front_down
#check Overlap.ends_down
#check Overlap.potential_down
#check Overlap.steps_le
#check Overlap.large_steps_le
#check Overlap.greedy_bound
#check Overlap.no_infinite
#check Overlap.greedy_unique
#check Overlap.greedy_exists
#check Overlap.all_seeds
#check Overlap.exact_standard
#check Overlap.question14_negative
#print axioms Overlap.subfree
#print axioms Overlap.free_take
#print axioms Overlap.free_drop
#print axioms Overlap.block_length
#print axioms Overlap.block_reverse
#print axioms Overlap.free_reverse
#print axioms Overlap.reverse_free
#print axioms Overlap.free_nil
#print axioms Overlap.prefix_iff
#print axioms Overlap.cons_free
#print axioms Overlap.check_spec
#print axioms Overlap.ins_length
#print axioms Overlap.ins_zero
#print axioms Overlap.ins_reverse
#print axioms Overlap.greedy_step
#print axioms Overlap.step_length
#print axioms Overlap.step_reverse
#print axioms Overlap.insert_at
#print axioms Overlap.insert_append
#print axioms Overlap.insert_front
#print axioms Overlap.insert_prefix_free
#print axioms Overlap.distant
#print axioms Overlap.copy_inside
#print axioms Overlap.forced_free
#print axioms Overlap.words_complete
#print axioms Overlap.appears
#print axioms Overlap.words_sound
#print axioms Overlap.starts_of_free
#print axioms Overlap.scan_spec
#print axioms Overlap.scan_001001
#print axioms Overlap.scan_001011
#print axioms Overlap.scan_001100
#print axioms Overlap.scan_001101
#print axioms Overlap.scan_010010
#print axioms Overlap.scan_010011
#print axioms Overlap.scan_010110
#print axioms Overlap.scan_011001
#print axioms Overlap.scan_011010
#print axioms Overlap.scan_011011
#print axioms Overlap.scan_100100
#print axioms Overlap.scan_100101
#print axioms Overlap.scan_100110
#print axioms Overlap.scan_101001
#print axioms Overlap.scan_101100
#print axioms Overlap.scan_101101
#print axioms Overlap.scan_110010
#print axioms Overlap.scan_110011
#print axioms Overlap.scan_110100
#print axioms Overlap.scan_110110
#print axioms Overlap.six_tails
#print axioms Overlap.certificate
#print axioms Overlap.interior_certificate
#print axioms Overlap.row_true
#print axioms Overlap.no_middle
#print axioms Overlap.near_end
#print axioms Overlap.front_le
#print axioms Overlap.front_down
#print axioms Overlap.ends_reverse
#print axioms Overlap.ends_le
#print axioms Overlap.left_down
#print axioms Overlap.ends_down
#print axioms Overlap.potential_le
#print axioms Overlap.potential_down
#print axioms Overlap.run_decrease
#print axioms Overlap.steps_le
#print axioms Overlap.large_steps_le
#print axioms Overlap.greedy_bound
#print axioms Overlap.no_infinite
#print axioms Overlap.greedy_unique
#print axioms Overlap.greedy_exists
#print axioms Overlap.stops_by_potential
#print axioms Overlap.all_seeds
#print axioms Overlap.append_sound
#print axioms Overlap.standard_test
#print axioms Overlap.stop_test
#print axioms Overlap.standard_run
#print axioms Overlap.terminal_stopped
#print axioms Overlap.exact_standard
#print axioms Overlap.question14_negative

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["BinaryWord", "Move", "Boundary", "Enumerator", "Ranking", "Scan", "Certificate", "LocalRules", "Potential", "Termination", "Question"]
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
