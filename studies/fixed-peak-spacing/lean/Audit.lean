import Base
import KBasic
import Profiles
import UniformVolume
import ValleyCut
import Chains
import KBoundsCore
import Realizable
import UniformRanks
import UniformSymmetry
import ValleyState
import ValleyPower
import Ordering
import KBoundsMono
import Uniform
import ValleyStep
import ValleySwap
import Context
import LowerMoment
import UpperMoment
import KBoundsUnit
import Valley
import KBoundsSteps
import KBounds
import Weights
import Marginals
import Gains
import Shortest
import Rates
import Improvement
import Gaps
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Peak

#print Peak.peaks
#print Peak.patternOf
#print Peak.count
#print Peak.marks
#print Peak.profile
#print Peak.scan
#print Peak.gaps
#print Peak.turan
#print Peak.maximal
#print Peak.equidistribution
#print Peak.indicator
#print Peak.vol
#print Peak.K
#print Peak.chain
#print Peak.mu
#print Peak.upperM
#print Peak.rate
#check Peak.uniform
#check Peak.valleys
#check Peak.formula
#check Peak.realizable
#check Peak.gaps_marks
#check Peak.count_profile
#check Peak.improvement
#check Peak.peakTransfer
#check Peak.maximumExists
#check Peak.positive_max
#check Peak.conjecture19a
#check Peak.allParameters
#check Peak.literalException
#print axioms Peak.K_cont
#print axioms Peak.K_symm
#print axioms Peak.K_pos
#print axioms Peak.K_nonneg
#print axioms Peak.K_zero
#print axioms Peak.swap
#print axioms Peak.K_comp
#print axioms Peak.chain_cont
#print axioms Peak.chain_comp
#print axioms Peak.chain_cons
#print axioms Peak.chain_append
#print axioms Peak.chain_reverse
#print axioms Peak.chain_nonneg
#print axioms Peak.chain_pos
#print axioms Peak.profile_cons_iff
#print axioms Peak.profile_sum_ge_two
#print axioms Peak.tail_profile
#print axioms Peak.marks_length
#print axioms Peak.marks_count
#print axioms Peak.first_gap
#print axioms Peak.marks_injective
#print axioms Peak.profile_exists
#print axioms Peak.admissible_tail
#print axioms Peak.peaks_admissible
#print axioms Peak.starts_false
#print axioms Peak.bump_mark
#print axioms Peak.build_profile
#print axioms Peak.count_profile
#print axioms Peak.splitFirst_mp
#print axioms Peak.splitFirst_list
#print axioms Peak.vol_eq_cube
#print axioms Peak.indicator_bound
#print axioms Peak.noTies_measurable
#print axioms Peak.onePeak_measurable
#print axioms Peak.peaks_measurable
#print axioms Peak.indicator_measurable
#print axioms Peak.indicator_integrable
#print axioms Peak.pair_distinct_ae
#print axioms Peak.injective_ae
#print axioms Peak.below_ae
#print axioms Peak.shuffle_apply
#print axioms Peak.shuffle_mp
#print axioms Peak.sum_by_symmetry
#print axioms Peak.peaks_map_mono
#print axioms Peak.noTies_nodup
#print axioms Peak.noTies_ends
#print axioms Peak.rank_embedding
#print axioms Peak.indicator_ranked
#print axioms Peak.pattern_sum
#print axioms Peak.uniform
#print axioms Peak.next_ne
#print axioms Peak.peaks_next
#print axioms Peak.state_split
#print axioms Peak.state_integrable
#print axioms Peak.mass_split
#print axioms Peak.mass_integrable
#print axioms Peak.cut_right
#print axioms Peak.cut_left
#print axioms Peak.state_lower
#print axioms Peak.state_higher
#print axioms Peak.vol_null
#print axioms Peak.mass_higher
#print axioms Peak.mass_peak
#print axioms Peak.mass_lower
#print axioms Peak.rising_int
#print axioms Peak.rising_right
#print axioms Peak.rising_piece
#print axioms Peak.falling_piece
#print axioms Peak.next_left
#print axioms Peak.next_right
#print axioms Peak.kernel_rec
#print axioms Peak.box_integrable
#print axioms Peak.rising_box
#print axioms Peak.kernel_mix
#print axioms Peak.rising_mix
#print axioms Peak.mass_endpoint
#print axioms Peak.mass_internal
#print axioms Peak.marks_len
#print axioms Peak.mass_chain
#print axioms Peak.mass_at_one
#print axioms Peak.valleys
#print axioms Peak.V.U
#print axioms Peak.I_le
#print axioms Peak.I_sub
#print axioms Peak.I_add
#print axioms Peak.I_mul
#print axioms Peak.I_rmul
#print axioms Peak.I_eq
#print axioms Peak.upOf
#print axioms Peak.downOf
#print axioms Peak.cross
#print axioms Peak.meanLower
#print axioms Peak.mu_mem
#print axioms Peak.I_power
#print axioms Peak.I_first
#print axioms Peak.lowerMean
#print axioms Peak.lowerMoment
#print axioms Peak.envelope_cont
#print axioms Peak.envelope_mono
#print axioms Peak.upperM_crossing
#print axioms Peak.Upper.monomial
#print axioms Peak.Upper.expansion
#print axioms Peak.Upper.rational
#print axioms Peak.Upper.weighted
#print axioms Peak.upperMoment
#print axioms Peak.outer_empty
#print axioms Peak.outer_full
#print axioms Peak.weightCont
#print axioms Peak.outer_mul
#print axioms Peak.outer_rmul
#print axioms Peak.outer_add
#print axioms Peak.outer_mono
#print axioms Peak.outer_congr
#print axioms Peak.Nice.comp
#print axioms Peak.outer_cont
#print axioms Peak.pair_flip
#print axioms Peak.pair_mul
#print axioms Peak.pair_add
#print axioms Peak.pair_mono
#print axioms Peak.pair_symm
#print axioms Peak.span
#print axioms Peak.K_two
#print axioms Peak.K_three
#print axioms Peak.KB.Fnn
#print axioms Peak.KB.Snn
#print axioms Peak.KB.Fleft
#print axioms Peak.KB.Sleft
#print axioms Peak.KB.Fright
#print axioms Peak.KB.Sright
#print axioms Peak.KB.increasing
#print axioms Peak.KB.scale
#print axioms Peak.K_mono
#print axioms Peak.KB.div_left
#print axioms Peak.KB.div_right
#print axioms Peak.KB.inc
#print axioms Peak.KB.dec
#print axioms Peak.K_inc_x
#print axioms Peak.K_dec_pow
#print axioms Peak.KB.ratio_add
#print axioms Peak.KB.ratio_sub
#print axioms Peak.KB.ratio_sq
#print axioms Peak.KB.unit_left
#print axioms Peak.KB.normalized_step
#print axioms Peak.KB.unit_right
#print axioms Peak.K_inc_one
#print axioms Peak.KB.steps
#print axioms Peak.KB.S_bound
#print axioms Peak.KB.F_bound
#print axioms Peak.KB.sharper
#print axioms Peak.K_step_pair
#print axioms Peak.K_step_lo
#print axioms Peak.K_step_hi
#print axioms Peak.K_step_sharp
#print axioms Peak.oneU
#print axioms Peak.tailNN
#print axioms Peak.tailEval
#print axioms Peak.Up.mul
#print axioms Peak.tailUp
#print axioms Peak.tailDown
#print axioms Peak.tailMono
#print axioms Peak.incPower
#print axioms Peak.decPower
#print axioms Peak.margCont
#print axioms Peak.margNN
#print axioms Peak.incX
#print axioms Peak.lowerCompare
#print axioms Peak.upperCompare
#print axioms Peak.lowerEdge
#print axioms Peak.upperEdge
#print axioms Peak.niceX
#print axioms Peak.niceY
#print axioms Peak.firstMoment
#print axioms Peak.pairLower
#print axioms Peak.pairUpper
#print axioms Peak.sharpLeft
#print axioms Peak.pairSharp
#print axioms Peak.minInt
#print axioms Peak.shortBound
#print axioms Peak.outerFirst
#print axioms Peak.pairThree
#print axioms Peak.pairTwo
#print axioms Peak.rate_lower
#print axioms Peak.easyRate
#print axioms Peak.sharpRate
#print axioms Peak.rate_upper
#print axioms Peak.bump
#print axioms Peak.balance
#print axioms Peak.improvement
#print axioms Peak.scan_false
#print axioms Peak.gaps_marks
#print axioms Peak.scan_data
#print axioms Peak.partBound
#print axioms Peak.dense
#print axioms Peak.sparseBound
#print axioms Peak.zeros
#print axioms Peak.initialOnes
#print axioms Peak.formula
#print axioms Peak.realizable
#print axioms Peak.positive_max
#print axioms Peak.peakTransfer
#print axioms Peak.conjecture19a
#print axioms Peak.initialSize
#print axioms Peak.maximumExists
#print axioms Peak.allParameters
#print axioms Peak.literalException

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Base", "KBasic", "Profiles", "UniformVolume", "ValleyCut", "Chains", "KBoundsCore", "Realizable", "UniformRanks", "UniformSymmetry", "ValleyState", "ValleyPower", "Ordering", "KBoundsMono", "Uniform", "ValleyStep", "ValleySwap", "Context", "LowerMoment", "UpperMoment", "KBoundsUnit", "Valley", "KBoundsSteps", "KBounds", "Weights", "Marginals", "Gains", "Shortest", "Rates", "Improvement", "Gaps", "Journal"]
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
