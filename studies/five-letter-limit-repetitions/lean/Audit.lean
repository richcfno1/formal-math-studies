import Limit.Cap
import Limit.Compact
import Limit.Uniform.Core
import Limit.Uniform.Mask
import Limit.Lists
import Limit.Uniform.Cert
import Limit.Definition
import Limit.Uniform.C6
import Limit.Uniform.MaskProof
import Five.Checks
import Limit.Uniform.Local
import Five.Bits
import Five.E45.Data
import Five.E46.Data
import Limit.Uniform.Long
import Five.Marker
import Five.E45.P01
import Five.E45.P02
import Five.E45.P03
import Five.E45.P04
import Five.E45.P05
import Five.E45.P10
import Five.E45.P12
import Five.E45.P13
import Five.E45.P14
import Five.E45.P15
import Five.E45.P20
import Five.E45.P21
import Five.E45.P23
import Five.E45.P24
import Five.E45.P25
import Five.E45.P30
import Five.E45.P31
import Five.E45.P32
import Five.E45.P34
import Five.E45.P35
import Five.E45.P40
import Five.E45.P41
import Five.E45.P42
import Five.E45.P43
import Five.E45.P45
import Five.E45.P50
import Five.E45.P51
import Five.E45.P52
import Five.E45.P53
import Five.E45.P54
import Five.E46.P01
import Five.E46.P02
import Five.E46.P03
import Five.E46.P04
import Five.E46.P05
import Five.E46.P10
import Five.E46.P12
import Five.E46.P13
import Five.E46.P14
import Five.E46.P15
import Five.E46.P20
import Five.E46.P21
import Five.E46.P23
import Five.E46.P24
import Five.E46.P25
import Five.E46.P30
import Five.E46.P31
import Five.E46.P32
import Five.E46.P34
import Five.E46.P35
import Five.E46.P40
import Five.E46.P41
import Five.E46.P42
import Five.E46.P43
import Five.E46.P45
import Five.E46.P50
import Five.E46.P51
import Five.E46.P52
import Five.E46.P53
import Five.E46.P54
import Limit.Uniform.Build
import Five.Statement
import Five.E45.Pairs
import Five.E46.Pairs
import Five.E45.Code
import Five.E46.Code
import Five.Image
import Five.E45.M0
import Five.E45.M1
import Five.E45.M2
import Five.E45.M3
import Five.E45.M4
import Five.E45.M5
import Five.E46.M0
import Five.E46.M1
import Five.E46.M2
import Five.E46.M3
import Five.E46.M4
import Five.E46.M5
import Five.Long
import Five.E45.Proof
import Five.E46.Proof
import Five.Result
import Five.Paper
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Five
import Limit

#print axioms Five.Block.proj
#print axioms Five.E45.checked
#print axioms Five.E45.distinct
#print axioms Five.E45.found01
#print axioms Five.E45.found02
#print axioms Five.E45.found03
#print axioms Five.E45.found04
#print axioms Five.E45.found05
#print axioms Five.E45.found10
#print axioms Five.E45.found12
#print axioms Five.E45.found13
#print axioms Five.E45.found14
#print axioms Five.E45.found15
#print axioms Five.E45.found20
#print axioms Five.E45.found21
#print axioms Five.E45.found23
#print axioms Five.E45.found24
#print axioms Five.E45.found25
#print axioms Five.E45.found30
#print axioms Five.E45.found31
#print axioms Five.E45.found32
#print axioms Five.E45.found34
#print axioms Five.E45.found35
#print axioms Five.E45.found40
#print axioms Five.E45.found41
#print axioms Five.E45.found42
#print axioms Five.E45.found43
#print axioms Five.E45.found45
#print axioms Five.E45.found50
#print axioms Five.E45.found51
#print axioms Five.E45.found52
#print axioms Five.E45.found53
#print axioms Five.E45.found54
#print axioms Five.E45.length
#print axioms Five.E45.present
#print axioms Five.E45.proper
#print axioms Five.E45.safe01
#print axioms Five.E45.safe02
#print axioms Five.E45.safe03
#print axioms Five.E45.safe04
#print axioms Five.E45.safe05
#print axioms Five.E45.safe10
#print axioms Five.E45.safe12
#print axioms Five.E45.safe13
#print axioms Five.E45.safe14
#print axioms Five.E45.safe15
#print axioms Five.E45.safe20
#print axioms Five.E45.safe21
#print axioms Five.E45.safe23
#print axioms Five.E45.safe24
#print axioms Five.E45.safe25
#print axioms Five.E45.safe30
#print axioms Five.E45.safe31
#print axioms Five.E45.safe32
#print axioms Five.E45.safe34
#print axioms Five.E45.safe35
#print axioms Five.E45.safe40
#print axioms Five.E45.safe41
#print axioms Five.E45.safe42
#print axioms Five.E45.safe43
#print axioms Five.E45.safe45
#print axioms Five.E45.safe50
#print axioms Five.E45.safe51
#print axioms Five.E45.safe52
#print axioms Five.E45.safe53
#print axioms Five.E45.safe54
#print axioms Five.E45.sizes
#print axioms Five.E45.small
#print axioms Five.E45.splitCount
#print axioms Five.E45.valid01
#print axioms Five.E45.valid02
#print axioms Five.E45.valid03
#print axioms Five.E45.valid04
#print axioms Five.E45.valid05
#print axioms Five.E45.valid10
#print axioms Five.E45.valid12
#print axioms Five.E45.valid13
#print axioms Five.E45.valid14
#print axioms Five.E45.valid15
#print axioms Five.E45.valid20
#print axioms Five.E45.valid21
#print axioms Five.E45.valid23
#print axioms Five.E45.valid24
#print axioms Five.E45.valid25
#print axioms Five.E45.valid30
#print axioms Five.E45.valid31
#print axioms Five.E45.valid32
#print axioms Five.E45.valid34
#print axioms Five.E45.valid35
#print axioms Five.E45.valid40
#print axioms Five.E45.valid41
#print axioms Five.E45.valid42
#print axioms Five.E45.valid43
#print axioms Five.E45.valid45
#print axioms Five.E45.valid50
#print axioms Five.E45.valid51
#print axioms Five.E45.valid52
#print axioms Five.E45.valid53
#print axioms Five.E45.valid54
#print axioms Five.E46.checked
#print axioms Five.E46.distinct
#print axioms Five.E46.found01
#print axioms Five.E46.found02
#print axioms Five.E46.found03
#print axioms Five.E46.found04
#print axioms Five.E46.found05
#print axioms Five.E46.found10
#print axioms Five.E46.found12
#print axioms Five.E46.found13
#print axioms Five.E46.found14
#print axioms Five.E46.found15
#print axioms Five.E46.found20
#print axioms Five.E46.found21
#print axioms Five.E46.found23
#print axioms Five.E46.found24
#print axioms Five.E46.found25
#print axioms Five.E46.found30
#print axioms Five.E46.found31
#print axioms Five.E46.found32
#print axioms Five.E46.found34
#print axioms Five.E46.found35
#print axioms Five.E46.found40
#print axioms Five.E46.found41
#print axioms Five.E46.found42
#print axioms Five.E46.found43
#print axioms Five.E46.found45
#print axioms Five.E46.found50
#print axioms Five.E46.found51
#print axioms Five.E46.found52
#print axioms Five.E46.found53
#print axioms Five.E46.found54
#print axioms Five.E46.length
#print axioms Five.E46.present
#print axioms Five.E46.proper
#print axioms Five.E46.safe01
#print axioms Five.E46.safe02
#print axioms Five.E46.safe03
#print axioms Five.E46.safe04
#print axioms Five.E46.safe05
#print axioms Five.E46.safe10
#print axioms Five.E46.safe12
#print axioms Five.E46.safe13
#print axioms Five.E46.safe14
#print axioms Five.E46.safe15
#print axioms Five.E46.safe20
#print axioms Five.E46.safe21
#print axioms Five.E46.safe23
#print axioms Five.E46.safe24
#print axioms Five.E46.safe25
#print axioms Five.E46.safe30
#print axioms Five.E46.safe31
#print axioms Five.E46.safe32
#print axioms Five.E46.safe34
#print axioms Five.E46.safe35
#print axioms Five.E46.safe40
#print axioms Five.E46.safe41
#print axioms Five.E46.safe42
#print axioms Five.E46.safe43
#print axioms Five.E46.safe45
#print axioms Five.E46.safe50
#print axioms Five.E46.safe51
#print axioms Five.E46.safe52
#print axioms Five.E46.safe53
#print axioms Five.E46.safe54
#print axioms Five.E46.shortest
#print axioms Five.E46.sizes
#print axioms Five.E46.small
#print axioms Five.E46.valid01
#print axioms Five.E46.valid02
#print axioms Five.E46.valid03
#print axioms Five.E46.valid04
#print axioms Five.E46.valid05
#print axioms Five.E46.valid10
#print axioms Five.E46.valid12
#print axioms Five.E46.valid13
#print axioms Five.E46.valid14
#print axioms Five.E46.valid15
#print axioms Five.E46.valid20
#print axioms Five.E46.valid21
#print axioms Five.E46.valid23
#print axioms Five.E46.valid24
#print axioms Five.E46.valid25
#print axioms Five.E46.valid30
#print axioms Five.E46.valid31
#print axioms Five.E46.valid32
#print axioms Five.E46.valid34
#print axioms Five.E46.valid35
#print axioms Five.E46.valid40
#print axioms Five.E46.valid41
#print axioms Five.E46.valid42
#print axioms Five.E46.valid43
#print axioms Five.E46.valid45
#print axioms Five.E46.valid50
#print axioms Five.E46.valid51
#print axioms Five.E46.valid52
#print axioms Five.E46.valid53
#print axioms Five.E46.valid54
#print axioms Five.Image.adj
#print axioms Five.Image.align
#print axioms Five.Image.atBoundary
#print axioms Five.Image.avoids
#print axioms Five.Image.bound
#print axioms Five.Image.counts
#print axioms Five.Image.critical_overlap
#print axioms Five.Image.distance
#print axioms Five.Image.exact_set
#print axioms Five.Image.fits
#print axioms Five.Image.inside
#print axioms Five.Image.long
#print axioms Five.Image.mono
#print axioms Five.Image.nearby
#print axioms Five.Image.position
#print axioms Five.Image.read
#print axioms Five.Image.readWindow
#print axioms Five.Image.shortest
#print axioms Five.Image.size
#print axioms Five.Image.strict
#print axioms Five.Image.tests
#print axioms Five.Image.ubiquitous
#print axioms Five.Image.unique
#print axioms Five.Paper.as_period
#print axioms Five.Paper.atLimit_iff
#print axioms Five.Paper.concat
#print axioms Five.Paper.cut_inj
#print axioms Five.Paper.free
#print axioms Five.Paper.literal
#print axioms Five.Paper.no_duplicates
#print axioms Five.Paper.translate
#print axioms Five.bit_splice_left
#print axioms Five.bit_splice_right
#print axioms Five.casesSix
#print axioms Five.conjecture_4_7
#print axioms Five.hits_spec
#print axioms Five.in_table
#print axioms Five.journal
#print axioms Five.left
#print axioms Five.listed
#print axioms Five.locate
#print axioms Five.merge
#print axioms Five.no_short
#print axioms Five.occurrence
#print axioms Five.oneRange
#print axioms Five.pick_spec
#print axioms Five.probes_on
#print axioms Five.recover
#print axioms Five.repeated
#print axioms Five.right
#print axioms Five.seg_eq
#print axioms Five.select_on
#print axioms Five.select_spec
#print axioms Five.six
#print axioms Five.source_exists
#print axioms Five.spec
#print axioms Five.spread_off
#print axioms Five.witnesses
#print axioms LimitWords.Safe.bound
#print axioms LimitWords.all_letters
#print axioms LimitWords.allowed
#print axioms LimitWords.attained
#print axioms LimitWords.cap_le
#print axioms LimitWords.cap_multiple
#print axioms LimitWords.cap_off
#print axioms LimitWords.compact
#print axioms LimitWords.cover
#print axioms LimitWords.div_le
#print axioms LimitWords.least_exists
#print axioms LimitWords.least_unique
#print axioms LimitWords.lower_large
#print axioms LimitWords.safe_iff
#print axioms LimitWords.seg_len
#print axioms LimitWords.seg_period
#print axioms LimitWords.within
#print axioms Uniform.Config.Algebra.qpos
#print axioms Uniform.Config.Algebra.ren_perm
#print axioms Uniform.Config.aligned
#print axioms Uniform.Config.base_loop
#print axioms Uniform.Config.build
#print axioms Uniform.Config.clean_base
#print axioms Uniform.Config.clean_expand
#print axioms Uniform.Config.good_base
#print axioms Uniform.Config.good_first
#print axioms Uniform.Config.lift_loop
#print axioms Uniform.Config.long
#print axioms Uniform.Config.next_boundary
#print axioms Uniform.Config.pack_at
#print axioms Uniform.Config.pair_at
#print axioms Uniform.Config.pair_test
#print axioms Uniform.Config.result
#print axioms Uniform.Config.room
#print axioms Uniform.Config.short
#print axioms Uniform.Config.sliding
#print axioms Uniform.Config.sync
#print axioms Uniform.Config.tag_at
#print axioms Uniform.Config.unlift
#print axioms Uniform.Loop.good_of_start
#print axioms Uniform.Perm.comp
#print axioms Uniform.Plane.next
#print axioms Uniform.Plane.project
#print axioms Uniform.Tracks.advance
#print axioms Uniform.Tracks.at_slot
#print axioms Uniform.Tracks.equal_bits
#print axioms Uniform.Tracks.equal_states
#print axioms Uniform.bit_low
#print axioms Uniform.bit_packed
#print axioms Uniform.checked6
#print axioms Uniform.flow_perm
#print axioms Uniform.mem_binary
#print axioms Uniform.sample_safe
#print axioms Uniform.tau_perm

#check Five.conjecture_4_7

#check Five.journal

#check Five.witnesses

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Limit.Cap", "Limit.Compact", "Limit.Uniform.Core", "Limit.Uniform.Mask", "Limit.Lists", "Limit.Uniform.Cert", "Limit.Definition", "Limit.Uniform.C6", "Limit.Uniform.MaskProof", "Five.Checks", "Limit.Uniform.Local", "Five.Bits", "Five.E45.Data", "Five.E46.Data", "Limit.Uniform.Long", "Five.Marker", "Five.E45.P01", "Five.E45.P02", "Five.E45.P03", "Five.E45.P04", "Five.E45.P05", "Five.E45.P10", "Five.E45.P12", "Five.E45.P13", "Five.E45.P14", "Five.E45.P15", "Five.E45.P20", "Five.E45.P21", "Five.E45.P23", "Five.E45.P24", "Five.E45.P25", "Five.E45.P30", "Five.E45.P31", "Five.E45.P32", "Five.E45.P34", "Five.E45.P35", "Five.E45.P40", "Five.E45.P41", "Five.E45.P42", "Five.E45.P43", "Five.E45.P45", "Five.E45.P50", "Five.E45.P51", "Five.E45.P52", "Five.E45.P53", "Five.E45.P54", "Five.E46.P01", "Five.E46.P02", "Five.E46.P03", "Five.E46.P04", "Five.E46.P05", "Five.E46.P10", "Five.E46.P12", "Five.E46.P13", "Five.E46.P14", "Five.E46.P15", "Five.E46.P20", "Five.E46.P21", "Five.E46.P23", "Five.E46.P24", "Five.E46.P25", "Five.E46.P30", "Five.E46.P31", "Five.E46.P32", "Five.E46.P34", "Five.E46.P35", "Five.E46.P40", "Five.E46.P41", "Five.E46.P42", "Five.E46.P43", "Five.E46.P45", "Five.E46.P50", "Five.E46.P51", "Five.E46.P52", "Five.E46.P53", "Five.E46.P54", "Limit.Uniform.Build", "Five.Statement", "Five.E45.Pairs", "Five.E46.Pairs", "Limit", "Five.E45.Code", "Five.E46.Code", "Five.Image", "Five.E45.M0", "Five.E45.M1", "Five.E45.M2", "Five.E45.M3", "Five.E45.M4", "Five.E45.M5", "Five.E46.M0", "Five.E46.M1", "Five.E46.M2", "Five.E46.M3", "Five.E46.M4", "Five.E46.M5", "Five.Long", "Five.E45.Proof", "Five.E46.Proof", "Five.Result", "Five.Paper", "Five"]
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
