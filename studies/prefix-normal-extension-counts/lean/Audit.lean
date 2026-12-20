import Words
import Envelope
import Criterion
import Segments
import Marking
import Tiles
import Rigidity
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Conjecture18
#print Prefix.Word
#print Prefix.wt
#print Prefix.S
#print Prefix.Normal
#print Prefix.Starts
#print Prefix.Fits
#print Prefix.words
#print Prefix.good
#print Prefix.exts
#print Prefix.ext
#print Prefix.Same
#print Prefix.B
#print Prefix.Q
#print Prefix.Cross
#print Prefix.packed
#print Prefix.G
#print Prefix.mark
#print Prefix.Barrier
#print Prefix.guard
#print Prefix.board
#print Prefix.row
#check Prefix.normal_iff
#check Prefix.Normal.greedy
#check Prefix.Normal.criterion
#check Prefix.Normal.pack
#check Prefix.Same.threshold
#check Prefix.Same.no_diverge
#check Prefix.Same.prefix
#check Prefix.Barrier.gain
#check Prefix.Barrier.blocks
#check Prefix.row_normal
#check Prefix.lower_growth
#check Prefix.upper_growth
#check Prefix.Barrier.separate
#check Prefix.Same.rigid
#check Prefix.Same.globalQ
#check Prefix.Same.shift
#check Prefix.Same.equal_length
#check Prefix.Same.unique
#check Prefix.conjecture18
#print axioms Prefix.mem_words
#print axioms Prefix.card_words
#print axioms Prefix.mem_good
#print axioms Prefix.mem_exts
#print axioms Prefix.wt_nil
#print axioms Prefix.wt_app
#print axioms Prefix.S_zero
#print axioms Prefix.S_nil
#print axioms Prefix.wt_le
#print axioms Prefix.S_len
#print axioms Prefix.S_sat
#print axioms Prefix.S_end
#print axioms Prefix.S_take
#print axioms Prefix.S_drop
#print axioms Prefix.S_app
#print axioms Prefix.S_left
#print axioms Prefix.S_right
#print axioms Prefix.S_after
#print axioms Prefix.S_mono
#print axioms Prefix.S_le
#print axioms Prefix.S_lip
#print axioms Prefix.eq_word
#print axioms Prefix.fits_check
#print axioms Prefix.fits_iff
#print axioms Prefix.normal_iff
#print axioms Prefix.Normal.sub
#print axioms Prefix.Starts.len
#print axioms Prefix.Starts.one
#print axioms Prefix.Starts.pos
#print axioms Prefix.Fits.take
#print axioms Prefix.Fits.drop
#print axioms Prefix.Fits.weaken
#print axioms Prefix.Normal.fits
#print axioms Prefix.Normal.tail
#print axioms Prefix.zeros_len
#print axioms Prefix.wt_zeros
#print axioms Prefix.S_zeros
#print axioms Prefix.fits_zeros
#print axioms Prefix.Fits.sep
#print axioms Prefix.Fits.pad
#print axioms Prefix.Fits.front
#print axioms Prefix.B_le
#print axioms Prefix.Fits.le
#print axioms Prefix.Fits.bound
#print axioms Prefix.Fits.all
#print axioms Prefix.B_len
#print axioms Prefix.B_zero
#print axioms Prefix.B_mono
#print axioms Prefix.B_sub
#print axioms Prefix.B_lip
#print axioms Prefix.Normal.Beq
#print axioms Prefix.Normal.Bend
#print axioms Prefix.Normal.BQ
#print axioms Prefix.realize
#print axioms Prefix.Normal.greedy
#print axioms Prefix.Normal.suffix
#print axioms Prefix.Normal.Qbound
#print axioms Prefix.Normal.Qzero
#print axioms Prefix.Q_mono
#print axioms Prefix.Normal.Qsub
#print axioms Prefix.fits_one
#print axioms Prefix.Normal.large
#print axioms Prefix.Normal.cross
#print axioms Prefix.Normal.criterion
#print axioms Prefix.cross_light
#print axioms Prefix.Normal.weight
#print axioms Prefix.Same.symm
#print axioms Prefix.Same.force
#print axioms Prefix.Fits.change
#print axioms Prefix.Same.step
#print axioms Prefix.Same.initial
#print axioms Prefix.wt_reverse
#print axioms Prefix.S_reverse
#print axioms Prefix.Fits.rev
#print axioms Prefix.packed_len
#print axioms Prefix.packed_blank
#print axioms Prefix.packed_count
#print axioms Prefix.Normal.pack
#print axioms Prefix.Same.threshold
#print axioms Prefix.Same.no_diverge
#print axioms Prefix.Same.prefix
#print axioms Prefix.cat_mem
#print axioms Prefix.cat_size
#print axioms Prefix.G_pos
#print axioms Prefix.G_upper
#print axioms Prefix.G_sub
#print axioms Prefix.G_pow
#print axioms Prefix.G_lower
#print axioms Prefix.part_len
#print axioms Prefix.mark_len
#print axioms Prefix.part_mark
#print axioms Prefix.part_before
#print axioms Prefix.mark_recover
#print axioms Prefix.barrier_exists
#print axioms Prefix.Barrier.locate
#print axioms Prefix.Barrier.gain
#print axioms Prefix.growth_gap
#print axioms Prefix.Barrier.many
#print axioms Prefix.Barrier.blocks
#print axioms Prefix.board_len
#print axioms Prefix.board_wt
#print axioms Prefix.row_next
#print axioms Prefix.row_size
#print axioms Prefix.row_card
#print axioms Prefix.row_fits
#print axioms Prefix.boosted
#print axioms Prefix.row_close
#print axioms Prefix.row_cross
#print axioms Prefix.row_normal
#print axioms Prefix.lower_growth
#print axioms Prefix.upper_growth
#print axioms Prefix.Barrier.separate
#print axioms Prefix.Same.rigid
#print axioms Prefix.Same.globalQ
#print axioms Prefix.Same.shift
#print axioms Prefix.Normal.hit
#print axioms Prefix.Cross.transfer
#print axioms Prefix.Same.equal_length
#print axioms Prefix.Same.unique
#print axioms Prefix.conjecture18

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Words", "Envelope", "Criterion", "Segments", "Marking", "Tiles", "Rigidity", "Conjecture18"]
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
