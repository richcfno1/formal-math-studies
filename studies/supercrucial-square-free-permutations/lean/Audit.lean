import Super.Basic
import Super.Mirror
import Super.Zig
import Super.Core
import Super.Profile
import Super.Ends
import Super.Glue
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Super

#print Super.Distinct
#print Super.Perm
#print Super.cmp
#print Super.Same
#print Super.Sq
#print Super.Free
#print Super.shift
#print Super.Extension
#print Super.SCrucial
#print Super.Journal
#print Super.edge
#print Super.lev
#print Super.core
#print Super.join
#check Super.construction
#check Super.family
#check Super.journal
#check Super.all_insertions
#print axioms Super.norm_same
#print axioms Super.norm_perm
#print axioms Super.Same.free
#print axioms Super.Same.crucial
#print axioms Super.small_zig
#print axioms Super.Free.zig
#print axioms Super.Zig.width
#print axioms Super.interior
#print axioms Super.layer
#print axioms Super.core_inj
#print axioms Super.core_zig
#print axioms Super.even_zig
#print axioms Super.core_free
#print axioms Super.supply
#print axioms Super.Sq.rev
#print axioms Super.Free.rev
#print axioms Super.Extension.rev
#print axioms Super.join_inj
#print axioms Super.join_profile
#print axioms Super.join_mirror
#print axioms Super.short_table
#print axioms Super.Profile.short
#print axioms Super.Profile.long
#print axioms Super.join_free
#print axioms Super.Profile.cut
#print axioms Super.Profile.end_pattern
#print axioms Super.locked
#print axioms Super.Profile.blocks
#print axioms Super.construction
#print axioms Super.family
#print axioms Super.journal
#print axioms Super.all_insertions

#check Super.Profile.comparison
#print axioms Super.Profile.comparison

#check Super.Profile.left
#print axioms Super.Profile.left

#check Super.Zig.period
#print axioms Super.Zig.period

#check Super.bounded
#print axioms Super.bounded

#check Super.core_bound
#print axioms Super.core_bound

#check Super.core_lt
#print axioms Super.core_lt

#check Super.core_order
#print axioms Super.core_order

#check Super.edge_perm
#print axioms Super.edge_perm

#check Super.first_bound
#print axioms Super.first_bound

#check Super.flip2
#print axioms Super.flip2

#check Super.join_bound
#print axioms Super.join_bound

#check Super.join_core
#print axioms Super.join_core

#check Super.join_first
#print axioms Super.join_first

#check Super.join_last
#print axioms Super.join_last

#check Super.lev_even
#print axioms Super.lev_even

#check Super.lev_max
#print axioms Super.lev_max

#check Super.lev_next
#print axioms Super.lev_next

#check Super.lev_rev
#print axioms Super.lev_rev

#check Super.lev_two
#print axioms Super.lev_two

#check Super.level_cmp
#print axioms Super.level_cmp

#check Super.mirror_cmp
#print axioms Super.mirror_cmp

#check Super.mirror_inj
#print axioms Super.mirror_inj

#check Super.rank_le
#print axioms Super.rank_le

#check Super.rank_lt
#print axioms Super.rank_lt

#check Super.rank_mono
#print axioms Super.rank_mono

#check Super.rank_strict
#print axioms Super.rank_strict

#check Super.squareB_iff
#print axioms Super.squareB_iff

#check Super.weight_lt
#print axioms Super.weight_lt

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Super.Basic", "Super.Mirror", "Super.Zig", "Super.Core", "Super.Profile", "Super.Ends", "Super.Glue", "Super"]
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
