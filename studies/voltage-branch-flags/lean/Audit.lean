import Main

#print Ramification.Plane
#print Ramification.ht
#print Ramification.adjoin
#print Ramification.aggregate
#print Ramification.Walk
#print Ramification.sheets
#print Ramification.Band
#print Ramification.allowed
#print Ramification.slice
#print Ramification.bins
#print Ramification.deduction
#print Ramification.volume
#print Ramification.capacity
#print Ramification.fits
#print Ramification.tally
#print Ramification.Job
#print Ramification.Test
#print Ramification.anchor
#print Ramification.values
#print Ramification.follows
#print Ramification.aligned
#print Ramification.watch
#print Ramification.signature
#print Ramification.records
#print Ramification.weight
#print Ramification.lot
#print Ramification.prepend
#print Ramification.words
#print Ramification.score
#print Ramification.lastRecord
#print Ramification.compulsory
#print Ramification.ceiling
#print Ramification.floorStep
#print Ramification.topStep
#print Ramification.compatible
#print Ramification.nested
#print Ramification.agrees
#print Ramification.debt
#print Ramification.upper
#print Ramification.attainable
#print Ramification.cuts
#print Ramification.inside
#print Ramification.meets
#print Ramification.Entry
#print Ramification.row
#print Ramification.registry
#print Ramification.finish
#print Ramification.poles
#print Ramification.ordered
#print Ramification.alignedWith
#print Ramification.lists
#print Ramification.balanced
#print Ramification.cap
#print Ramification.usable
#print Ramification.gate
#print Ramification.chargedAux
#print Ramification.charged
#print Ramification.Piece
#print Ramification.slots
#print Ramification.seeded
#print Ramification.pieceWords
#print Ramification.pieceCount
#print Ramification.jointWords
#print Ramification.productCount
#print Ramification.transitiveWords
#print Ramification.surface
#print Ramification.presentation
#print Ramification.follow
#print Ramification.mainFace
#print Ramification.polygons
#print Ramification.punctureCells
#print Ramification.euler
#print Ramification.conjugates
#print Ramification.equivalent
#print Ramification.normalized
#print Ramification.relabel
#print Ramification.singletonTest

#check Ramification.walk_iff
#check Ramification.component_count
#check Ramification.weight_count
#check Ramification.transfer
#check Ramification.trajectory_count
#check Ramification.spectrum_exact
#check Ramification.full_criterion
#check Ramification.target_criterion
#check Ramification.charged_count
#check Ramification.factorization
#check Ramification.transitive_count
#check Ramification.surface_mem
#check Ramification.surface_formula
#check Ramification.branched_euler
#check Ramification.fibre_rigidity
#check Ramification.unmarked_count
#check Ramification.fixed_obstruction
#check Ramification.cover_exists

#print axioms Ramification.adjoin_le
#print axioms Ramification.adjoin_of_mem
#print axioms Ramification.into_adjoin
#print axioms Ramification.adjoin_exchange
#print axioms Ramification.adjoin_coset
#print axioms Ramification.aggregate_le
#print axioms Ramification.aggregate_append
#print axioms Ramification.ht_adjoin
#print axioms Ramification.ht_meet
#print axioms Ramification.card_plane
#print axioms Ramification.walk_chain
#print axioms Ramification.walk_repeat
#print axioms Ramification.sheets_span
#print axioms Ramification.walk_add
#print axioms Ramification.walk_iff
#print axioms Ramification.component_index
#print axioms Ramification.connected_iff
#print axioms Ramification.component_count
#print axioms Ramification.face_returns
#print axioms Ramification.mem_slice
#print axioms Ramification.slice_witness
#print axioms Ramification.slice_size
#print axioms Ramification.mem_bins
#print axioms Ramification.bin_size
#print axioms Ramification.full_bin
#print axioms Ramification.capacity_eq
#print axioms Ramification.tally_aux
#print axioms Ramification.tally_count
#print axioms Ramification.advance
#print axioms Ramification.watch_bot
#print axioms Ramification.watch_chain
#print axioms Ramification.ordinary_height
#print axioms Ramification.fixed_records
#print axioms Ramification.nested_bins
#print axioms Ramification.bounded_bins
#print axioms Ramification.lot_loose
#print axioms Ramification.weight_count
#print axioms Ramification.prepend_mem
#print axioms Ramification.prepend_card
#print axioms Ramification.words_cons
#print axioms Ramification.words_len
#print axioms Ramification.terminal_height
#print axioms Ramification.transfer
#print axioms Ramification.trajectory_count
#print axioms Ramification.trajectory_exists
#print axioms Ramification.ht_mono
#print axioms Ramification.stay_iff
#print axioms Ramification.grow_iff
#print axioms Ramification.one_loop
#print axioms Ramification.step_interval
#print axioms Ramification.upper_mono
#print axioms Ramification.agrees_tail
#print axioms Ramification.attainable_cons
#print axioms Ramification.debt_realized
#print axioms Ramification.upper_realized
#print axioms Ramification.spectrum_bounds
#print axioms Ramification.spectrum_exact
#print axioms Ramification.upper_cuts
#print axioms Ramification.full_criterion
#print axioms Ramification.inside_pole
#print axioms Ramification.inside_iff
#print axioms Ramification.inside_words
#print axioms Ramification.inside_nested
#print axioms Ramification.meets_of_word
#print axioms Ramification.target_criterion
#print axioms Ramification.registry_watch
#print axioms Ramification.registry_follows
#print axioms Ramification.registry_aligned
#print axioms Ramification.registry_last
#print axioms Ramification.lists_step
#print axioms Ramification.lists_end
#print axioms Ramification.lists_len
#print axioms Ramification.lists_count
#print axioms Ramification.lists_empty
#print axioms Ramification.lists_snoc
#print axioms Ramification.lists_last
#print axioms Ramification.sum_poles
#print axioms Ramification.align_after
#print axioms Ramification.sum_contained
#print axioms Ramification.cap_injective
#print axioms Ramification.cap_condition
#print axioms Ramification.closing_image
#print axioms Ramification.closing_card
#print axioms Ramification.ordered_snoc
#print axioms Ramification.charged_snoc
#print axioms Ramification.charged_count
#print axioms Ramification.empty_cap
#print axioms Ramification.piece_order
#print axioms Ramification.piece_iff
#print axioms Ramification.piece_advance
#print axioms Ramification.seed_tail
#print axioms Ramification.joint_iff
#print axioms Ramification.piece_count
#print axioms Ramification.factorization
#print axioms Ramification.finish_append
#print axioms Ramification.joint_height
#print axioms Ramification.joint_count
#print axioms Ramification.component_profile
#print axioms Ramification.joint_connected
#print axioms Ramification.transitive_count
#print axioms Ramification.surface_order
#print axioms Ramification.surface_seeded
#print axioms Ramification.actual_branches
#print axioms Ramification.surface_mem
#print axioms Ramification.surface_shape
#print axioms Ramification.surface_formula
#print axioms Ramification.follow_sum
#print axioms Ramification.face_translation
#print axioms Ramification.identity_faces
#print axioms Ramification.ramified_cells
#print axioms Ramification.branched_euler
#print axioms Ramification.conjugates_edge
#print axioms Ramification.translates
#print axioms Ramification.conjugates_map
#print axioms Ramification.fibre_rigidity
#print axioms Ramification.map_determined
#print axioms Ramification.relabel_size
#print axioms Ramification.relabel_self
#print axioms Ramification.relabel_map
#print axioms Ramification.relabel_iff
#print axioms Ramification.unmarked_count
#print axioms Ramification.singleton_count
#print axioms Ramification.fixed_obstruction
#print axioms Ramification.first_branch_obstruction
#print axioms Ramification.cover_exists
