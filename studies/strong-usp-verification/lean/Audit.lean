import Main

-- Input language, matching model, tensor construction and verifier.
#print SUSP.Family
#print SUSP.Row
#print SUSP.Edges
#print SUSP.Linear
#print SUSP.target
#print SUSP.Perfect
#print SUSP.HasPM
#print SUSP.HasAlt
#print SUSP.Mark
#print SUSP.Perm
#print SUSP.Perm.run
#print SUSP.slot
#print SUSP.Column
#print SUSP.shift
#print SUSP.fill
#print SUSP.pick
#print SUSP.color
#print SUSP.columnEquiv
#print SUSP.good
#print SUSP.survives
#print SUSP.exactlyTwo
#print SUSP.Strong
#print SUSP.Gadget
#print SUSP.linearize
#print SUSP.Triple
#print SUSP.listEdges
#print SUSP.ValidInput
#print SUSP.ListWitness
#print SUSP.ListMatch
#print SUSP.paddedEdges
#print SUSP.inputEdges
#print SUSP.Cert.Word
#print SUSP.Cert.Table
#print SUSP.Cert.Triple
#print SUSP.Cert.Witness
#print SUSP.Cert.code
#print SUSP.Cert.slotOK
#print SUSP.Cert.rowOK
#print SUSP.Cert.different
#print SUSP.Cert.check
#print SUSP.Cert.symbols
#print SUSP.Cert.word
#print SUSP.Cert.table
#print SUSP.dim
#print SUSP.decode
#print SUSP.rawEdge
#print SUSP.Arithmetic.Tensor
#print SUSP.Arithmetic.radix
#print SUSP.Arithmetic.localTensor
#print SUSP.Arithmetic.IsLift
#print SUSP.Arithmetic.restrictedPower
#print SUSP.Arithmetic.bit
#print SUSP.Arithmetic.Pair
#print SUSP.Arithmetic.diagonal
#print SUSP.Arithmetic.nonDiag
#print SUSP.Arithmetic.offPermanent
#print SUSP.Arithmetic.admitted
#print SUSP.Arithmetic.witnesses
#print SUSP.Arithmetic.Wide
#print SUSP.Arithmetic.precision
#print SUSP.Arithmetic.Alternative
#print SUSP.Arithmetic.graph
#print SUSP.Arithmetic.matchingEquiv
#print SUSP.Arithmetic.readBlock
#print SUSP.rowList
#print SUSP.fixedCols
#print SUSP.baseCols
#print SUSP.colList
#print SUSP.headPart
#print SUSP.fixedPart
#print SUSP.pairLetter
#print SUSP.writeRow
#print SUSP.writeTable
#print SUSP.graph
#print SUSP.digits
#print SUSP.reduce
#print SUSP.Cert.nonStrong
#print SUSP.Cert.encTable
#print SUSP.Cert.encTriple
#print SUSP.Cert.valid
#print SUSP.Cert.bad
#print SUSP.Cert.validCheck
#print SUSP.Cert.badCheck
#print SUSP.Cert.letter
#print SUSP.Cert.puzzle
#print SUSP.Cert.StrongUSP
#print SUSP.encTriples
#print SUSP.compilePuzzle
#print SUSP.Arithmetic.repeatCols
#print SUSP.Arithmetic.fixed
#print SUSP.Arithmetic.ZeroBlock
#print Cslib.Complexity.ThreeDM
#print Cslib.Complexity.PolyTimeReducible
#print Cslib.Complexity.coNPComplete
#print axioms Cslib.Complexity.ThreeDM_npComplete

-- Principal statements and boundary checks.
#check SUSP.strongUSP_coNPComplete
#check SUSP.compiled_valid
#check SUSP.compile_strong
#check SUSP.compile_time
#check SUSP.Arithmetic.fixed_readBlock
#check SUSP.Arithmetic.zeroBlock_coNPComplete
#check SUSP.source_example
#check SUSP.negative_example
#check SUSP.support
#check SUSP.target_iff
#check SUSP.linearize_iff
#check SUSP.Arithmetic.residue_eq_matching_count
#check SUSP.Cert.encoded_witness_length

-- Every named theorem in the study.
#print axioms SUSP.xx
#print axioms SUSP.xy
#print axioms SUSP.xz
#print axioms SUSP.yx
#print axioms SUSP.yy
#print axioms SUSP.yz
#print axioms SUSP.zx
#print axioms SUSP.zy
#print axioms SUSP.zz
#print axioms SUSP.fillD
#print axioms SUSP.color_injective
#print axioms SUSP.family_card
#print axioms SUSP.column_card
#print axioms SUSP.describe
#print axioms SUSP.linearize_linear
#print axioms SUSP.expand
#print axioms SUSP.onX
#print axioms SUSP.onY
#print axioms SUSP.onZ
#print axioms SUSP.shrink
#print axioms SUSP.linearize_iff
#print axioms SUSP.liftPerfect
#print axioms SUSP.p_of_d
#print axioms SUSP.q_of_p
#print axioms SUSP.p_of_q
#print axioms SUSP.forceP
#print axioms SUSP.readback
#print axioms SUSP.target_iff
#print axioms SUSP.perm_val
#print axioms SUSP.perm_coord
#print axioms SUSP.hasPM_map_listEdges_iff
#print axioms SUSP.hasPM_listEdges_iff
#print axioms SUSP.perm_succ
#print axioms SUSP.hasPM_paddedEdges_iff
#print axioms SUSP.hasPM_inputEdges_iff
#print axioms SUSP.hasPM_input_iff
#print axioms SUSP.hasPM_map_inputEdges_iff
#print axioms SUSP.paired
#print axioms SUSP.alt_iff_perms
#print axioms SUSP.strong_iff
#print axioms SUSP.diag
#print axioms SUSP.dcase
#print axioms SUSP.pcase
#print axioms SUSP.qcase
#print axioms SUSP.shape
#print axioms SUSP.only_target
#print axioms SUSP.support
#print axioms SUSP.Cert.check_iff
#print axioms SUSP.Cert.witness_length
#print axioms SUSP.Cert.witness_rows
#print axioms SUSP.Cert.witness_symbols
#print axioms SUSP.Cert.word_length
#print axioms SUSP.Cert.table_length
#print axioms SUSP.Cert.table_valid
#print axioms SUSP.Cert.code_injective
#print axioms SUSP.Cert.word_injective
#print axioms SUSP.Cert.word_getD
#print axioms SUSP.Cert.slot_iff
#print axioms SUSP.Cert.rowOK_iff
#print axioms SUSP.Cert.paired
#print axioms SUSP.Cert.notStrong_iff
#print axioms SUSP.Cert.perm_map
#print axioms SUSP.Cert.project
#print axioms SUSP.Cert.certificate_iff
#print axioms SUSP.rawEdge_iff
#print axioms SUSP.edgeShape
#print axioms SUSP.decode_old
#print axioms SUSP.decode_false
#print axioms SUSP.decode_true
#print axioms SUSP.decode_fresh
#print axioms SUSP.onGadget_iff
#print axioms SUSP.rawEdge_spec
#print axioms SUSP.Arithmetic.localTensor_isLift
#print axioms SUSP.Arithmetic.shifted_isLift
#print axioms SUSP.Arithmetic.localTensor_pos
#print axioms SUSP.Arithmetic.restrictedPower_pos
#print axioms SUSP.Arithmetic.mod_prod
#print axioms SUSP.Arithmetic.mod_sum
#print axioms SUSP.Arithmetic.mod_bit_prod
#print axioms SUSP.Arithmetic.restrictedPower_modEq
#print axioms SUSP.Arithmetic.residue_support
#print axioms SUSP.Arithmetic.mem_witnesses
#print axioms SUSP.Arithmetic.witness_bound
#print axioms SUSP.Arithmetic.offPermanent_modEq
#print axioms SUSP.Arithmetic.precision_wide
#print axioms SUSP.Arithmetic.Wide.one_lt
#print axioms SUSP.Arithmetic.residue_count
#print axioms SUSP.Arithmetic.residue_eq_matching_count
#print axioms SUSP.Arithmetic.readBlock_count
#print axioms SUSP.Arithmetic.residue_zero_iff
#print axioms SUSP.Arithmetic.compatible
#print axioms SUSP.Arithmetic.strong_iff_residue
#print axioms SUSP.arithmetic_iff
#print axioms SUSP.extraction
#print axioms SUSP.rotation
#print axioms SUSP.relabel
#print axioms SUSP.rowList_all
#print axioms SUSP.rowList_nodup
#print axioms SUSP.colList_all
#print axioms SUSP.colList_len
#print axioms SUSP.base_part
#print axioms SUSP.fixed_part
#print axioms SUSP.pair_part
#print axioms SUSP.list_vals
#print axioms SUSP.word_rule
#print axioms SUSP.write_spec
#print axioms SUSP.dim_min
#print axioms SUSP.induced
#print axioms SUSP.encoded_linear
#print axioms SUSP.strong_reduction
#print axioms SUSP.reduce_correct
#print axioms SUSP.Cert.isPerm_eq_count
#print axioms SUSP.Cert.length_perm
#print axioms SUSP.Cert.length_projections
#print axioms SUSP.Cert.encoded_witness_length
#print axioms SUSP.Cert.polytime_isPerm
#print axioms SUSP.Cert.polytime_slotOK
#print axioms SUSP.Cert.polytime_check
#print axioms SUSP.Cert.nonStrong_mem_NP
#print axioms SUSP.Cert.valid_table
#print axioms SUSP.Cert.bad_compl_table_iff
#print axioms SUSP.Cert.validCheck_iff
#print axioms SUSP.Cert.polytime_validCheck
#print axioms SUSP.Cert.badCheck_iff
#print axioms SUSP.Cert.polytime_badCheck
#print axioms SUSP.Cert.bad_mem_NP
#print axioms SUSP.Cert.bad_compl_mem_coNP
#print axioms SUSP.Cert.code_letter
#print axioms SUSP.Cert.word_puzzle
#print axioms SUSP.Cert.table_puzzle
#print axioms SUSP.Cert.puzzle_injective
#print axioms SUSP.Cert.StrongUSP_eq
#print axioms SUSP.dim_time
#print axioms SUSP.rawEdge_time
#print axioms SUSP.fixed_rule
#print axioms SUSP.fixed_time
#print axioms SUSP.pair_time
#print axioms SUSP.row_time
#print axioms SUSP.reduce_time
#print axioms SUSP.compile_time
#print axioms SUSP.compile_correct
#print axioms SUSP.failure_reduction
#print axioms SUSP.failure_complete
#print axioms SUSP.compiled_valid
#print axioms SUSP.compile_bad
#print axioms SUSP.compile_strong
#print axioms SUSP.reduction_to_bad
#print axioms SUSP.bad_complete
#print axioms SUSP.strongUSP_coNPComplete
#print axioms SUSP.Arithmetic.fixed_power
#print axioms SUSP.Arithmetic.fixed_readBlock
#print axioms SUSP.Arithmetic.fixed_criterion
#print axioms SUSP.Arithmetic.zeroBlock_eq
#print axioms SUSP.Arithmetic.zeroBlock_coNPComplete
#print axioms SUSP.source_example
#print axioms SUSP.negative_example

/- Inspect every local declaration, including private helpers, generated
declarations and the vendored dependency closure. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut visited : Nat := 0
  let mut total : Nat := 0
  for idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]!
    unless [`USP, `Main, `Cslib, `CslibFrontier].any (·.isPrefixOf m) do continue
    visited := visited + 1
    let names := env.header.moduleData[idx]!.constNames
    let mut thms : Nat := 0
    for n in names do
      let some c := env.find? n | throwError "missing declaration {n}"
      if c.isTheorem then thms := thms + 1
      for a in (← collectAxioms n) do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "{n} depends on {a}"
    IO.println s!"CHECK {m} ({names.size} declarations, {thms} theorems)"
    total := total + thms
  unless visited == 493 do throwError "expected 493 proof modules, found {visited}"
  IO.println s!"Checked {total} theorems across {visited} modules."
