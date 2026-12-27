import Main

/- Menus -/
#print Coupons.Law
#print Coupons.mean
#print Coupons.Linked
#print Coupons.pickMax
#print Coupons.peak
#print Coupons.eval
#print Coupons.win
#print Coupons.hit
#print Coupons.flip
#print Coupons.Tolerance
#print Coupons.posSet
#print Coupons.peel

#check Coupons.eval_flip_aux

#print axioms Coupons.mean_const
#print axioms Coupons.mean_add
#print axioms Coupons.mean_scale
#print axioms Coupons.mean_mono
#print axioms Coupons.mean_shift
#print axioms Coupons.peak_mem
#print axioms Coupons.le_peak
#print axioms Coupons.peak_le
#print axioms Coupons.eval_shift
#print axioms Coupons.mem_flip
#print axioms Coupons.flip_twice
#print axioms Coupons.mem_posSet
#print axioms Coupons.peak_peel
#print axioms Coupons.eval_peel
#print axioms Coupons.eval_flip_aux
#print axioms Coupons.eval_flip

/- Balance -/
#print Coupons.Stock
#print Coupons.Record
#print Coupons.cap
#print Coupons.takeOne
#print Coupons.Plan
#print Coupons.Greedy
#print Coupons.Least
#print Coupons.firstMin
#print Coupons.defaultPlan
#print Coupons.Prize
#print Coupons.Move
#print Coupons.play
#print Coupons.opt

#check Coupons.opt_move
#check Coupons.regret

#print axioms Coupons.firstMin_spec
#print axioms Coupons.default_greedy
#print axioms Coupons.record_refl
#print axioms Coupons.cap_take
#print axioms Coupons.take_comm
#print axioms Coupons.take_tie
#print axioms Coupons.move_le
#print axioms Coupons.move_cap
#print axioms Coupons.move_step
#print axioms Coupons.opt_bounds
#print axioms Coupons.play_le_opt
#print axioms Coupons.opt_move
#print axioms Coupons.greedy_gap
#print axioms Coupons.regret

/- Diagnosis -/
#print Coupons.target
#print Coupons.Meets
#print Coupons.deadlines
#print Coupons.Universal
#print Coupons.missing
#print Coupons.testPrize
#print Coupons.priority
#print Coupons.TwoRound

#check Coupons.cap_full
#check Coupons.two_round_identity
#check Coupons.two_round_iff
#check Coupons.universal_iff_two
#check Coupons.tested_regret

#print axioms Coupons.cap_full
#print axioms Coupons.meets_mono
#print axioms Coupons.priority_greedy
#print axioms Coupons.priority_first
#print axioms Coupons.last_round
#print axioms Coupons.two_round_identity
#print axioms Coupons.flip_erase
#print axioms Coupons.flip_fixed
#print axioms Coupons.two_round_iff
#print axioms Coupons.universal_iff_two
#print axioms Coupons.tested_regret

/- Symmetry -/
#print Coupons.mass
#print Coupons.variation
#print Coupons.contrast
#print Coupons.Controlled
#print Coupons.SymmetricLaw
#print Coupons.raw
#print Coupons.normalizer
#print Coupons.alternating
#print Coupons.direction
#print Coupons.BlockUniform

#check Coupons.atom_bound
#check Coupons.variation_bound
#check Coupons.controlled_iff
#check Coupons.classification
#check Coupons.variation_eq
#check Coupons.alternating_test
#check Coupons.alternating_variation
#check Coupons.linked_trans
#check Coupons.block_classification

#print axioms Coupons.cube_bound
#print axioms Coupons.atom_bound
#print axioms Coupons.weight_sum
#print axioms Coupons.variation_bound
#print axioms Coupons.avoidance
#print axioms Coupons.contrast_eq
#print axioms Coupons.flip_comp
#print axioms Coupons.flip_insert
#print axioms Coupons.linked_symm
#print axioms Coupons.controlled_iff
#print axioms Coupons.symmetric_iff
#print axioms Coupons.classification
#print axioms Coupons.variation_eq
#print axioms Coupons.raw_pos
#print axioms Coupons.raw_nonneg
#print axioms Coupons.normalizer_pos
#print axioms Coupons.alternating_mass
#print axioms Coupons.alternating_linked
#print axioms Coupons.alternating_atom
#print axioms Coupons.alternating_test
#print axioms Coupons.alternating_variation
#print axioms Coupons.mass_pos
#print axioms Coupons.menu_nonnegative
#print axioms Coupons.mass_link
#print axioms Coupons.linked_trans
#print axioms Coupons.flip_card
#print axioms Coupons.class_mass
#print axioms Coupons.block_classification

/- Shocks -/
#print Coupons.Rate
#print Coupons.shocks
#print Coupons.count
#print Coupons.prefer
#print Coupons.curve

#check Coupons.shock_test
#check Coupons.prefer_curve
#check Coupons.success_interval

#print axioms Coupons.shock_mean
#print axioms Coupons.flip_loss
#print axioms Coupons.shock_hit
#print axioms Coupons.shock_test
#print axioms Coupons.cap_split
#print axioms Coupons.count_le
#print axioms Coupons.vacant
#print axioms Coupons.count_step
#print axioms Coupons.prefer_greedy
#print axioms Coupons.missed
#print axioms Coupons.sum_fresh
#print axioms Coupons.full_pick
#print axioms Coupons.prefer_curve
#print axioms Coupons.curve_nonneg
#print axioms Coupons.curve_antitone
#print axioms Coupons.success_interval

/- Main -/
#print Coupons.lossConstant
#print Coupons.RegretFactor
#print Coupons.NoveltyFactor
#print Coupons.RecoveryFactor
#print Coupons.FromZero
#print Coupons.branch
#print Coupons.AtStock
#print Coupons.SizeCutoff
#print Coupons.omitOne
#print Coupons.HorizonSuffices

#check Coupons.hot_product
#check Coupons.shock_gap
#check Coupons.small_shocks
#check Coupons.sharp_regret
#check Coupons.sharp_novelty
#check Coupons.sharp_recovery
#check Coupons.isolate
#check Coupons.zero_atom
#check Coupons.from_zero_iff
#check Coupons.empty_classification
#check Coupons.short_tests_fail
#check Coupons.sharp_horizon

#print axioms Coupons.hot_step
#print axioms Coupons.hot_product
#print axioms Coupons.hot_upper
#print axioms Coupons.cold_lower
#print axioms Coupons.curve_gap
#print axioms Coupons.empty_curve
#print axioms Coupons.shock_gap
#print axioms Coupons.small_shocks
#print axioms Coupons.factor_restrict
#print axioms Coupons.novelty_necessary
#print axioms Coupons.sharp_regret
#print axioms Coupons.sharp_novelty
#print axioms Coupons.sharp_recovery
#print axioms Coupons.branch_greedy
#print axioms Coupons.after_branch
#print axioms Coupons.isolate
#print axioms Coupons.cover
#print axioms Coupons.cap_seen
#print axioms Coupons.zero_contrast
#print axioms Coupons.proper_mass
#print axioms Coupons.zero_atom
#print axioms Coupons.from_zero_iff
#print axioms Coupons.empty_classification
#print axioms Coupons.fresh_play
#print axioms Coupons.fresh_test
#print axioms Coupons.short_tests_fail
#print axioms Coupons.sharp_horizon
