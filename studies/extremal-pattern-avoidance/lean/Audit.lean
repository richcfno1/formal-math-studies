import Syn
import Meaning
import CheckSF
import Resync
import Lengths
import Coding
import Tape
import Finite
import Traps
import Thue
import Runs
import Spacer
import Extremal
import Binary
import Greedy
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Patterns
#print Patterns.Pattern
#print Patterns.Admits
#print Patterns.Contains
#print Patterns.Avoid
#print Patterns.Arbitrary
#print Patterns.Index
#print Patterns.Extremal
#print Patterns.Conjecture15
#print Patterns.pat
#print Patterns.Legal
#print Patterns.Greedy
#print Patterns.Steps
#print Patterns.Infinite
#print Patterns.Limit
#print Patterns.InfiniteLimit
#print Patterns.Conjecture16
#print Patterns.terminal
#print Patterns.runs
#print Patterns.cap
#check Patterns.contains_pat
#check Patterns.length_min
#check Patterns.cap_formula
#check Patterns.extremal
#check Patterns.exact_index
#check Patterns.from_first
#check Patterns.obstruction_family
#check Patterns.refute15
#check Patterns.refute16
#check Patterns.journal
#check Patterns.unrestricted
#print axioms Thue.SF.part
#print axioms Thue.SF.rev
#print axioms Thue.reverse_exp
#print axioms Thue.revCode
#print axioms Thue.short_prefix
#print axioms Thue.short_suffix
#print axioms Thue.Markers.parse
#print axioms Thue.PrefixCode.decode
#print axioms Thue.Local.rev
#print axioms Thue.near_end
#print axioms Thue.end_marker
#print axioms Thue.right_half
#print axioms Thue.center
#print axioms Thue.Coding.lift
#print axioms Thue.Match.cut
#print axioms Thue.later_cons
#print axioms Thue.hit_cons
#print axioms Thue.hit_full
#print axioms Thue.scan_spec
#print axioms Thue.later_square
#print axioms Thue.square_later
#print axioms Thue.free_spec
#print axioms Thue.allN_spec
#print axioms Thue.markB_spec
#print axioms Thue.checked
#print axioms Thue.SF.different
#print axioms Thue.testSmall_spec
#print axioms Thue.substitution
#print axioms Thue.leech_code
#print axioms Thue.leech_free
#print axioms Thue.leech_length
#print axioms Thue.source
#print axioms Patterns.Contains.part
#print axioms Patterns.Contains.around
#print axioms Patterns.unique_image
#print axioms Patterns.images_from_list
#print axioms Patterns.support
#print axioms Patterns.tokens
#print axioms Patterns.admits_pat
#print axioms Patterns.contains_pat
#print axioms Patterns.long_member
#print axioms Patterns.min_sum
#print axioms Patterns.loose_min
#print axioms Patterns.width_step
#print axioms Patterns.cap_grows
#print axioms Patterns.cap_strict
#print axioms Patterns.cap_loose
#print axioms Patterns.short_cap
#print axioms Patterns.lengths_distinct
#print axioms Patterns.length_min
#print axioms Patterns.distinct_of_map
#print axioms Patterns.by_lengths
#print axioms Patterns.tape_length
#print axioms Patterns.tape_sizes
#print axioms Patterns.tape_word
#print axioms Patterns.dims_pos
#print axioms Patterns.dims_long
#print axioms Patterns.dims_distinct
#print axioms Patterns.tape_letter
#print axioms Patterns.tape_long
#print axioms Patterns.legal_base
#print axioms Patterns.base_eq
#print axioms Patterns.mono
#print axioms Patterns.Legal.snoc
#print axioms Patterns.inside_base
#print axioms Patterns.right_trap
#print axioms Patterns.tail_head
#print axioms Patterns.left_trap
#print axioms Patterns.runs_cons
#print axioms Patterns.runs_add
#print axioms Patterns.runs_length
#print axioms Patterns.terminal_length
#print axioms Patterns.runs_mem
#print axioms Patterns.runs_sorted
#print axioms Patterns.single_run
#print axioms Patterns.terminal_count
#print axioms Patterns.constant_factor
#print axioms Patterns.terminal_avoids
#print axioms Patterns.split_run
#print axioms Patterns.cut_runs
#print axioms Patterns.inside_insert
#print axioms Patterns.after
#print axioms Patterns.before
#print axioms Patterns.extremal
#print axioms Patterns.subdivide
#print axioms Patterns.spacer
#print axioms Patterns.gap_pattern
#print axioms Patterns.Avoid.part
#print axioms Patterns.two_letters
#print axioms Patterns.change_of_nonconstant
#print axioms Patterns.two_options
#print axioms Patterns.frequent
#print axioms Patterns.must_return
#print axioms Patterns.binary_obstruction
#print axioms Patterns.small_impossible
#print axioms Patterns.three
#print axioms Patterns.exact_index
#print axioms Patterns.Greedy.unique
#print axioms Patterns.Steps.stops
#print axioms Patterns.before_suffix
#print axioms Patterns.blocked
#print axioms Patterns.next
#print axioms Patterns.traverse
#print axioms Patterns.from_first
#print axioms Patterns.twice_tri
#print axioms Patterns.cap_formula
#print axioms Patterns.obstruction_family
#print axioms Patterns.refute15
#print axioms Patterns.refute16
#print axioms Patterns.journal
#print axioms Patterns.unrestricted

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Syn", "Meaning", "CheckSF", "Resync", "Lengths", "Coding", "Tape", "Finite", "Traps", "Thue", "Runs", "Spacer", "Extremal", "Binary", "Greedy", "Patterns"]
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
