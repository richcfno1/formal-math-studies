import Main

/- Two checks on the boundary and an instance above one half. -/
example : Spectrum.ExactAt true 2 3 25 :=
  Spectrum.above_half (by decide) (by decide) 25

example : Spectrum.Frankl ↔ ¬ Spectrum.ExactAt false 1 2 1 :=
  Spectrum.frankl_iff (by decide)

#print Spectrum.degree
#print Spectrum.Profile
#print Spectrum.Cofull
#print Spectrum.Separating
#print Spectrum.Regular
#print Spectrum.square
#print Spectrum.liftRow
#print Spectrum.pad
#print Spectrum.trace
#print Spectrum.Thick
#print Spectrum.Stable
#print Spectrum.Possible
#print Spectrum.Built
#print Spectrum.Below
#print Spectrum.ExactAt
#print Spectrum.RegularFrankl
#print Spectrum.Universal
#print Spectrum.Frankl

#check Spectrum.frankl_iff
#check Spectrum.regular_frankl_iff
#check Spectrum.universal_test
#check Spectrum.threshold_iff
#check Spectrum.Below.realize
#check Spectrum.Stable.drop
#check Spectrum.Stable.gap
#check Spectrum.Stable.attained
#check Spectrum.balanced_drop
#check Spectrum.above_half
#check Spectrum.four_points

#print axioms Spectrum.Cofull.separating
#print axioms Spectrum.Profile.count
#print axioms Spectrum.Profile.positive
#print axioms Spectrum.join_inj
#print axioms Spectrum.square_card
#print axioms Spectrum.Profile.square
#print axioms Spectrum.mem_lift
#print axioms Spectrum.lift_inj
#print axioms Spectrum.separate_rows
#print axioms Spectrum.pad_card
#print axioms Spectrum.pad_cofull
#print axioms Spectrum.pad_omissions
#print axioms Spectrum.Profile.pad
#print axioms Spectrum.trace_pad
#print axioms Spectrum.Thick.survivors
#print axioms Spectrum.stable_pad
#print axioms Spectrum.Possible.square
#print axioms Spectrum.Built.possible
#print axioms Spectrum.Possible.pad
#print axioms Spectrum.Possible.grow
#print axioms Spectrum.Possible.margin
#print axioms Spectrum.Possible.rounds
#print axioms Spectrum.Possible.exact
#print axioms Spectrum.Below.realize
#print axioms Spectrum.Stable.drop
#print axioms Spectrum.Stable.gap
#print axioms Spectrum.Stable.attained
#print axioms Spectrum.ExactAt.lower
#print axioms Spectrum.threshold_iff
#print axioms Spectrum.regular_frankl_iff
#print axioms Spectrum.balanced_drop
#print axioms Spectrum.binary
#print axioms Spectrum.above_half
#print axioms Spectrum.universal_iff
#print axioms Spectrum.universal_test
#print axioms Spectrum.frankl_iff
#print axioms Spectrum.four_points

#print FranklProduct.Family
#print FranklProduct.join
#print FranklProduct.freq
#print FranklProduct.Bound
#print FranklProduct.copies
#print FranklProduct.power
#print FranklProduct.Compatible
#print FranklProduct.big
#print FranklProduct.small
#print FranklProduct.box
#print FranklProduct.orbit
#print FranklProduct.above
#print FranklProduct.Strict
#print FranklProduct.PairCriterion

#check FranklProduct.Bound.transfer
#check FranklProduct.Bound.tilt
#check FranklProduct.Bound.mix
#check FranklProduct.Bound.pivot
#check FranklProduct.frankl_iff_pair
#check Spectrum.boolean_iff
#check Spectrum.frankl_pair
#check Spectrum.pair_test

#print axioms FranklProduct.gap
#print axioms FranklProduct.copies_card
#print axioms FranklProduct.copies_freq
#print axioms FranklProduct.uncurry_inj
#print axioms FranklProduct.power_closed
#print axioms FranklProduct.power_nonempty
#print axioms FranklProduct.power_lower
#print axioms FranklProduct.power_upper
#print axioms FranklProduct.Bound.transfer
#print axioms FranklProduct.uncurry_box_inj
#print axioms FranklProduct.box_mem
#print axioms FranklProduct.box_card
#print axioms FranklProduct.box_freq
#print axioms FranklProduct.in_orbit
#print axioms FranklProduct.in_above
#print axioms FranklProduct.compatible_boxes
#print axioms FranklProduct.orbit_card
#print axioms FranklProduct.strictly_smaller
#print axioms FranklProduct.big_boxes
#print axioms FranklProduct.box_inj
#print axioms FranklProduct.freq_equiv
#print axioms FranklProduct.orbit_average
#print axioms FranklProduct.Bound.tilt
#print axioms FranklProduct.Bound.mix
#print axioms FranklProduct.Bound.pivot
#print axioms FranklProduct.frankl_iff_pair
#print axioms Spectrum.boolean_iff
#print axioms Spectrum.frankl_pair
#print axioms Spectrum.pair_test
