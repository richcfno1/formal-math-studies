import Position
import Classes
import Ones
import Twos
import Classification
import Conjecture1
import Threes
import Fours
import Fives
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import AllHeaps
#print Minnie.Pos
#print Minnie.AtLeast
#print Minnie.Uniform
#print Minnie.put
#print Minnie.Move
#print Minnie.N
#print Minnie.P
#print Minnie.halves
#print Minnie.allEven
#print Minnie.TypeTwo
#print Minnie.Hypothesis
#print Minnie.target
#print Minnie.Triple
#print Minnie.steps
#print Minnie.depth
#print Minnie.Regular
#print Minnie.Quint
#print Minnie.Core
#print Minnie.Losing
#check Minnie.Move.smaller
#check Minnie.win_iff
#check Minnie.lose_iff
#check Minnie.toggle
#check Minnie.oneWin
#check Minnie.oneLose
#check Minnie.oddTail
#check Minnie.fours
#check Minnie.twoWin
#check Minnie.twoLose
#check Minnie.threeLose
#check Minnie.large
#check Minnie.twoTail
#check Minnie.classify
#check Minnie.one_iff
#check Minnie.two_iff
#check Minnie.conjecture1
#check Minnie.winning_move
#check Minnie.unique_reduction
#check Minnie.three_iff
#check Minnie.four_iff
#check Minnie.five_iff
#check Minnie.all_heaps
#print axioms Minnie.floor_nil
#print axioms Minnie.floor_cons
#print axioms Minnie.uniform_cons
#print axioms Minnie.AtLeast.mono
#print axioms Minnie.Uniform.bound
#print axioms Minnie.split_min
#print axioms Minnie.put_zero
#print axioms Minnie.put_pos
#print axioms Minnie.put_total
#print axioms Minnie.put_swap
#print axioms Minnie.Move.smaller
#print axioms Minnie.Move.valid
#print axioms Minnie.win_iff
#print axioms Minnie.lose_iff
#print axioms Minnie.P_zero
#print axioms Minnie.win_by
#print axioms Minnie.Move.erase
#print axioms Minnie.Move.reduce
#print axioms Minnie.Move.keep
#print axioms Minnie.Move.other
#print axioms Minnie.move_cases
#print axioms Minnie.win_single
#print axioms Minnie.halves_zero
#print axioms Minnie.halves_cons
#print axioms Minnie.even_cons
#print axioms Minnie.even_nil
#print axioms Minnie.not_nil
#print axioms Minnie.toggle
#print axioms Minnie.toggle_two
#print axioms Minnie.same_four
#print axioms Minnie.five_halves
#print axioms Minnie.some_not_five
#print axioms Minnie.descend_two
#print axioms Minnie.no_three
#print axioms Minnie.oneLose
#print axioms Minnie.oddTail
#print axioms Minnie.fours_even
#print axioms Minnie.fours
#print axioms Minnie.remove_one
#print axioms Minnie.oneWin
#print axioms Minnie.twos_other
#print axioms Minnie.twoLose
#print axioms Minnie.take_three
#print axioms Minnie.twoWin
#print axioms Minnie.threeLose
#print axioms Minnie.large
#print axioms Minnie.twoTail
#print axioms Minnie.classify
#print axioms Minnie.one_iff
#print axioms Minnie.odd_tail
#print axioms Minnie.two_iff
#print axioms Minnie.large_win
#print axioms Minnie.conjecture1
#print axioms Minnie.rest_win
#print axioms Minnie.winning_move
#print axioms Minnie.unique_reduction
#print axioms Minnie.strip_four
#print axioms Minnie.floor_34
#print axioms Minnie.get_big
#print axioms Minnie.three_necessary
#print axioms Minnie.Triple.tailN
#print axioms Minnie.three_self
#print axioms Minnie.three_cut
#print axioms Minnie.three_iff
#print axioms Minnie.uniform_even
#print axioms Minnie.four_others
#print axioms Minnie.four_uniform
#print axioms Minnie.no_small
#print axioms Minnie.four_iff
#print axioms Minnie.depth_cons
#print axioms Minnie.regular_cons
#print axioms Minnie.Regular.bound
#print axioms Minnie.steps_next
#print axioms Minnie.next_four
#print axioms Minnie.next_two
#print axioms Minnie.some_step
#print axioms Minnie.has_six
#print axioms Minnie.has_seven
#print axioms Minnie.five_necessary
#print axioms Minnie.Quint.tailN
#print axioms Minnie.five_self
#print axioms Minnie.five_cut
#print axioms Minnie.five_iff
#print axioms Minnie.Core.sound
#print axioms Minnie.P.core
#print axioms Minnie.positive_without_one
#print axioms Minnie.odd_core
#print axioms Minnie.all_heaps

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Position", "Classes", "Ones", "Twos", "Classification", "Conjecture1", "Threes", "Fours", "Fives", "AllHeaps"]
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
