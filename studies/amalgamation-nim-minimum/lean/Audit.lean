import Position
import Encoding
import Certificate
import Strategy
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Minimum
#print Amalgamation.Pos
#print Amalgamation.Valid
#print Amalgamation.put
#print Amalgamation.Move
#print Amalgamation.rank
#print Amalgamation.N
#print Amalgamation.P
#print Amalgamation.four
#print Amalgamation.Premise
#print Amalgamation.Conjecture10
#print Amalgamation.code
#print Amalgamation.freq
#print Amalgamation.key
#print Amalgamation.cutKey
#print Amalgamation.mergeKey
#print Amalgamation.play
#print Amalgamation.support
#print Amalgamation.firsts
#print Amalgamation.Tree
#print Amalgamation.contains
#print Amalgamation.covered
#print Amalgamation.check
#print Amalgamation.others
#check Amalgamation.Move.smaller
#check Amalgamation.win_iff
#check Amalgamation.lose_iff
#check Amalgamation.read_count
#check Amalgamation.play_sound
#check Amalgamation.first_complete
#check Amalgamation.response
#check Amalgamation.sound
#check Amalgamation.win_sound
#check Amalgamation.others_complete
#check Amalgamation.counterexample
#check Amalgamation.conjecture10_false
#check Amalgamation.classify
#check Amalgamation.minimum
#check Amalgamation.root_size
#print axioms Amalgamation.valid_cons
#print axioms Amalgamation.Move.smaller
#print axioms Amalgamation.Move.card
#print axioms Amalgamation.Move.valid
#print axioms Amalgamation.win_iff
#print axioms Amalgamation.lose_iff
#print axioms Amalgamation.weight
#print axioms Amalgamation.heaps
#print axioms Amalgamation.four_valid
#print axioms Amalgamation.code_cons
#print axioms Amalgamation.split_digit
#print axioms Amalgamation.read_count
#print axioms Amalgamation.top_bound
#print axioms Amalgamation.code_four
#print axioms Amalgamation.cut_code
#print axioms Amalgamation.merge_code
#print axioms Amalgamation.play_sound
#print axioms Amalgamation.mem_support
#print axioms Amalgamation.first_merge
#print axioms Amalgamation.first_complete
#print axioms Amalgamation.access
#print axioms Amalgamation.response
#print axioms Amalgamation.sound
#print axioms Amalgamation.win_sound
#print axioms Amalgamation.others_complete
#print axioms Amalgamation.checked
#print axioms Amalgamation.starts
#print axioms Amalgamation.root
#print axioms Amalgamation.counterexample
#print axioms Amalgamation.conjecture10_false
#print axioms Amalgamation.classify
#print axioms Amalgamation.minimum
#print axioms Amalgamation.root_size
#print axioms Amalgamation.start_count
#print axioms Amalgamation.first_count
#print axioms Amalgamation.row_count
#print axioms Amalgamation.reply_count

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Position", "Encoding", "Certificate", "Strategy", "Minimum"]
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
