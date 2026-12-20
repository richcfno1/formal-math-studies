import Closures
import Slots
import Overlap
import Tail
import Mass
import Credit
import Budget
import Windows
import Complexity
import Directive
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal

#print SixN.Stream
#print SixN.Mirror
#print SixN.Closes
#print SixN.Directed
#print SixN.Generalized
#print SixN.Pal
#print SixN.Next
#check SixN.Generalized.normal
#print SixN.Fits
#print SixN.slot
#check SixN.overlap
#print SixN.part
#print SixN.tailAt
#check SixN.forward
#print SixN.Credit
#check SixN.credit
#print SixN.Budget
#check SixN.budget
#print SixN.Block
#print SixN.factor
#print SixN.window
#check SixN.reach
#print SixN.language
#print SixN.complexity
#check SixN.mem_language
#check SixN.six_n
#check SixN.stronger
#check SixN.empty_factor
#print SixN.Goes
#print SixN.grow
#print SixN.generated
#check SixN.construction
#check SixN.unique
#check SixN.exact_definition
#check SixN.journal
#check SixN.improved

#print axioms SixN.one
#print axioms SixN.Mirror.unique
#print axioms SixN.Closes.bound
#print axioms SixN.Closes.upper
#print axioms SixN.Mirror.shift
#print axioms SixN.Closes.intermediate
#print axioms SixN.Directed.grows
#print axioms SixN.Generalized.long
#print axioms SixN.Generalized.normal
#print axioms SixN.spec
#print axioms SixN.limit
#print axioms SixN.Fits.le
#print axioms SixN.at_least
#print axioms SixN.slot_empty
#print axioms SixN.Mirror.enter
#print axioms SixN.Next.replace
#print axioms SixN.Next.keep
#print axioms SixN.next_before
#print axioms SixN.cut
#print axioms SixN.xor_swap
#print axioms SixN.candidate
#print axioms SixN.slot_upper
#print axioms SixN.overlap
#print axioms SixN.match_one
#print axioms SixN.forward
#print axioms SixN.recent
#print axioms SixN.keep_tail
#print axioms SixN.loop_match
#print axioms SixN.switch_match
#print axioms SixN.both_eq
#print axioms SixN.mass_eq
#print axioms SixN.mass_other
#print axioms SixN.Next.mass_change
#print axioms SixN.Next.switched_mass
#print axioms SixN.initial
#print axioms SixN.Next.trim
#print axioms SixN.Credit.loop
#print axioms SixN.both_rebate
#print axioms SixN.Next.switch
#print axioms SixN.credit
#print axioms SixN.total_eq
#print axioms SixN.Next.same_cut
#print axioms SixN.make_budget
#print axioms SixN.budget
#print axioms SixN.Match.same_window
#print axioms SixN.Listed.translate
#print axioms SixN.stable
#print axioms SixN.span
#print axioms SixN.cross
#print axioms SixN.reach
#print axioms SixN.row_bound
#print axioms SixN.row_mem
#print axioms SixN.rows_bound
#print axioms SixN.rows_mem
#print axioms SixN.mem_language
#print axioms SixN.bound
#print axioms SixN.letters
#print axioms SixN.six_n
#print axioms SixN.stronger
#print axioms SixN.empty_factor
#print axioms SixN.Closes.congr
#print axioms SixN.Closes.unique
#print axioms SixN.Closes.exists_extension
#print axioms SixN.can_step
#print axioms SixN.grows
#print axioms SixN.reached
#print axioms SixN.stable_prefix
#print axioms SixN.agrees
#print axioms SixN.construction
#print axioms SixN.unique
#print axioms SixN.exact_definition
#print axioms SixN.journal
#print axioms SixN.improved

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Closures", "Slots", "Overlap", "Tail", "Mass", "Credit", "Budget", "Windows", "Complexity", "Directive", "Journal"]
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
