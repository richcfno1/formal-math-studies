import Main

open StrictMajority

/- The one-point cube, two inseparable points, and a strict majority. -/
example : 2 * freq (Finset.univ : Family Unit) () = (Finset.univ : Family Unit).card :=
  cube_balanced ()

example : Pattern ({fun _ => false, fun _ => true} : Family Bool) (fun _ => true) := by
  exact pattern_of_mem (by simp)

example : ¬ Pattern ({fun _ => false, fun _ => true} : Family Bool) (fun b => b) := by
  intro h
  have he := h.2 true false (by simp)
  exact (by decide : true ≠ false) he

example : 2 * freq ({fun _ => true} : Family Unit) () > 1 := by decide

#print StrictMajority.Family
#print StrictMajority.join
#print StrictMajority.freq
#print StrictMajority.Bound
#print StrictMajority.copies
#print StrictMajority.power
#print StrictMajority.Compatible
#print StrictMajority.big
#print StrictMajority.small
#print StrictMajority.box
#print StrictMajority.mass
#print StrictMajority.sizeLog
#print StrictMajority.addBlank
#print StrictMajority.pairBlank
#print StrictMajority.word
#print StrictMajority.allowed
#print StrictMajority.cover
#print StrictMajority.liftFamily
#print StrictMajority.slice
#print StrictMajority.Decrease
#print StrictMajority.Balanced
#print StrictMajority.PairLower
#print StrictMajority.Poonen
#print StrictMajority.ones
#print StrictMajority.zeros
#print StrictMajority.Pattern
#print StrictMajority.restrictRow

#check StrictMajority.gap
#check StrictMajority.copies_card
#check StrictMajority.copies_freq
#check StrictMajority.uncurry_inj
#check StrictMajority.power_closed
#check StrictMajority.power_nonempty
#check StrictMajority.power_lower
#check StrictMajority.power_upper
#check StrictMajority.Bound.transfer
#check StrictMajority.uncurry_box_inj
#check StrictMajority.box_mem
#check StrictMajority.box_card
#check StrictMajority.box_freq
#check StrictMajority.box_positive
#check StrictMajority.box_log
#check StrictMajority.box_mass
#check StrictMajority.Bound.mix
#check StrictMajority.sum_addBlank
#check StrictMajority.sum_pairBlank
#check StrictMajority.blank_gap
#check StrictMajority.blank_strict
#check StrictMajority.shuffle_sum
#check StrictMajority.shuffle_lt
#check StrictMajority.allowed_sup
#check StrictMajority.box_join
#check StrictMajority.cover_compatible
#check StrictMajority.word_mem
#check StrictMajority.cover_used
#check StrictMajority.word_size
#check StrictMajority.conflict
#check StrictMajority.Bound.shuffle
#check StrictMajority.lift_positive
#check StrictMajority.lift_closed
#check StrictMajority.lift_log
#check StrictMajority.lift_mass
#check StrictMajority.Bound.strict
#check StrictMajority.by_label
#check StrictMajority.pairs_by_label
#check StrictMajority.mass_by_label
#check StrictMajority.slices_closed
#check StrictMajority.Bound.projection
#check StrictMajority.split_size
#check StrictMajority.single_decrease
#check StrictMajority.pair_decrease
#check StrictMajority.split_card
#check StrictMajority.split_freq
#check StrictMajority.positive_iff
#check StrictMajority.closed_zeros
#check StrictMajority.pattern_of_mem
#check StrictMajority.half_zeros
#check StrictMajority.vanishes_or_copy
#check StrictMajority.pair_exact
#check StrictMajority.same_zeros
#check StrictMajority.pattern_restrict
#check StrictMajority.restrict_inj
#check StrictMajority.equality_patterns
#check StrictMajority.equality_cube
#check StrictMajority.poonen_of_pair
#check StrictMajority.cube_balanced
#check StrictMajority.Poonen.bound
#check StrictMajority.Bound.balanced
#check StrictMajority.Bound.pairLower
#check StrictMajority.Bound.patterns
#check StrictMajority.frankl_iff_poonen

#print axioms StrictMajority.gap
#print axioms StrictMajority.copies_card
#print axioms StrictMajority.copies_freq
#print axioms StrictMajority.uncurry_inj
#print axioms StrictMajority.power_closed
#print axioms StrictMajority.power_nonempty
#print axioms StrictMajority.power_lower
#print axioms StrictMajority.power_upper
#print axioms StrictMajority.Bound.transfer
#print axioms StrictMajority.uncurry_box_inj
#print axioms StrictMajority.box_mem
#print axioms StrictMajority.box_card
#print axioms StrictMajority.box_freq
#print axioms StrictMajority.box_positive
#print axioms StrictMajority.box_log
#print axioms StrictMajority.box_mass
#print axioms StrictMajority.Bound.mix
#print axioms StrictMajority.sum_addBlank
#print axioms StrictMajority.sum_pairBlank
#print axioms StrictMajority.blank_gap
#print axioms StrictMajority.blank_strict
#print axioms StrictMajority.shuffle_sum
#print axioms StrictMajority.shuffle_lt
#print axioms StrictMajority.allowed_sup
#print axioms StrictMajority.box_join
#print axioms StrictMajority.cover_compatible
#print axioms StrictMajority.word_mem
#print axioms StrictMajority.cover_used
#print axioms StrictMajority.word_size
#print axioms StrictMajority.conflict
#print axioms StrictMajority.Bound.shuffle
#print axioms StrictMajority.lift_positive
#print axioms StrictMajority.lift_closed
#print axioms StrictMajority.lift_log
#print axioms StrictMajority.lift_mass
#print axioms StrictMajority.Bound.strict
#print axioms StrictMajority.by_label
#print axioms StrictMajority.pairs_by_label
#print axioms StrictMajority.mass_by_label
#print axioms StrictMajority.slices_closed
#print axioms StrictMajority.Bound.projection
#print axioms StrictMajority.split_size
#print axioms StrictMajority.single_decrease
#print axioms StrictMajority.pair_decrease
#print axioms StrictMajority.split_card
#print axioms StrictMajority.split_freq
#print axioms StrictMajority.positive_iff
#print axioms StrictMajority.closed_zeros
#print axioms StrictMajority.pattern_of_mem
#print axioms StrictMajority.half_zeros
#print axioms StrictMajority.vanishes_or_copy
#print axioms StrictMajority.pair_exact
#print axioms StrictMajority.same_zeros
#print axioms StrictMajority.pattern_restrict
#print axioms StrictMajority.restrict_inj
#print axioms StrictMajority.equality_patterns
#print axioms StrictMajority.equality_cube
#print axioms StrictMajority.poonen_of_pair
#print axioms StrictMajority.cube_balanced
#print axioms StrictMajority.Poonen.bound
#print axioms StrictMajority.Bound.balanced
#print axioms StrictMajority.Bound.pairLower
#print axioms StrictMajority.Bound.patterns
#print axioms StrictMajority.frankl_iff_poonen
