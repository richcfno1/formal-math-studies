import Syn
import CheckSF
import Resync
import Coding
import Finite
import Tiles
import Edges
import Source
import TileMarks
import LocalTiles
import Rules
import Walk
import SealCheck
import Seals
import Run
import Sites
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Nonchalant
#print Nonchalant.Letter
#print Nonchalant.Word
#print Nonchalant.SF
#print Nonchalant.ins
#print Nonchalant.Allowed
#print Nonchalant.Internal
#print Nonchalant.Extension
#print Nonchalant.AtLeast
#print Nonchalant.Greedy
#print Nonchalant.InfiniteRun
#print Nonchalant.Stops
#print Nonchalant.Conjecture11
#print Nonchalant.Conjecture10
#print Nonchalant.site
#print Nonchalant.seed
#print Nonchalant.holes
#print Nonchalant.board
#print Nonchalant.route
#print Nonchalant.group
#print Nonchalant.pattern
#print Nonchalant.tag
#check Nonchalant.Coding.lift
#check Nonchalant.restore
#check Nonchalant.repair
#check Nonchalant.stopping_family
#check Nonchalant.refute11
#check Nonchalant.all_lengths
#check Nonchalant.prove10
#print axioms Nonchalant.SF.part
#print axioms Nonchalant.SF.rev
#print axioms Nonchalant.reverse_exp
#print axioms Nonchalant.revCode
#print axioms Nonchalant.short_prefix
#print axioms Nonchalant.short_suffix
#print axioms Nonchalant.Markers.parse
#print axioms Nonchalant.PrefixCode.decode
#print axioms Nonchalant.Local.rev
#print axioms Nonchalant.near_end
#print axioms Nonchalant.end_marker
#print axioms Nonchalant.right_half
#print axioms Nonchalant.center
#print axioms Nonchalant.Coding.lift
#print axioms Nonchalant.Match.cut
#print axioms Nonchalant.later_cons
#print axioms Nonchalant.hit_cons
#print axioms Nonchalant.hit_full
#print axioms Nonchalant.scan_spec
#print axioms Nonchalant.later_square
#print axioms Nonchalant.square_later
#print axioms Nonchalant.free_spec
#print axioms Nonchalant.allN_spec
#print axioms Nonchalant.markB_spec
#print axioms Nonchalant.checked
#print axioms Nonchalant.SF.different
#print axioms Nonchalant.testSmall_spec
#print axioms Nonchalant.substitution
#print axioms Nonchalant.tileCoding
#print axioms Nonchalant.leech_code
#print axioms Nonchalant.pattern_code
#print axioms Nonchalant.leech_free
#print axioms Nonchalant.pattern_free
#print axioms Nonchalant.leech_length
#print axioms Nonchalant.source
#print axioms Nonchalant.Path.pair
#print axioms Nonchalant.Path.cut
#print axioms Nonchalant.route_path
#print axioms Nonchalant.SF.fresh
#print axioms Nonchalant.tagged
#print axioms Nonchalant.route_free
#print axioms Nonchalant.neighborhoods
#print axioms Nonchalant.Path.localCheck
#print axioms Nonchalant.Greedy.unique
#print axioms Nonchalant.Stops.finite
#print axioms Nonchalant.insert_left
#print axioms Nonchalant.insert_right
#print axioms Nonchalant.Allowed.left
#print axioms Nonchalant.Allowed.right
#print axioms Nonchalant.gap_test
#print axioms Nonchalant.seam_test
#print axioms Nonchalant.board_free
#print axioms Nonchalant.gap_limit
#print axioms Nonchalant.seam
#print axioms Nonchalant.Path.limit
#print axioms Nonchalant.closed
#print axioms Nonchalant.restore
#print axioms Nonchalant.decoded
#print axioms Nonchalant.clean
#print axioms Nonchalant.route_split
#print axioms Nonchalant.fill
#print axioms Nonchalant.repair
#print axioms Nonchalant.seed_free
#print axioms Nonchalant.finite_seed
#print axioms Nonchalant.board_output
#print axioms Nonchalant.output_cons
#print axioms Nonchalant.block_size
#print axioms Nonchalant.output_size
#print axioms Nonchalant.seed_size
#print axioms Nonchalant.distinct_gap
#print axioms Nonchalant.many
#print axioms Nonchalant.patch
#print axioms Nonchalant.output_patch
#print axioms Nonchalant.site_free
#print axioms Nonchalant.seed_many
#print axioms Nonchalant.prefix_many
#print axioms Nonchalant.stopping_family
#print axioms Nonchalant.refute11
#print axioms Nonchalant.all_lengths
#print axioms Nonchalant.prove10

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Syn", "CheckSF", "Resync", "Coding", "Finite", "Tiles", "Edges", "Source", "TileMarks", "LocalTiles", "Rules", "Walk", "SealCheck", "Seals", "Run", "Sites", "Nonchalant"]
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
