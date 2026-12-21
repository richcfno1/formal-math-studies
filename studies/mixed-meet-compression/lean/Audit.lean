import Main

open Orient Finset

/- One row forced at coordinate 0 distinguishes the two operations.
Both members of a complete pair are retained by a shift. -/
example : shift 0 ({{0}} : Family (Fin 1)) = {∅} := by decide
example : expand 0 ({{0}} : Family (Fin 1)) = {∅,{0}} := by decide
example : shift 0 ({∅,{0}} : Family (Fin 1)) = {∅,{0}} := by decide
example : ((3 * 6)^3 : ℕ) < 3^8 ∧ (3^8 : ℕ) < (3 * 7)^3 := by decide

#print Orient.Family
#print Orient.lower
#print Orient.shift
#print Orient.expand
#print Orient.step
#print Orient.Schedule
#print Orient.valid
#print Orient.run
#print Orient.compress
#print Orient.IsMeet
#print Orient.product
#print Orient.common
#print Orient.Covered
#print Orient.Deletable
#print Orient.Stable
#print Orient.Closed
#print Orient.traceRow
#print Orient.LeastAbove
#print Orient.expansions
#print Orient.examplePair
#print Orient.exampleSchedule
#print Orient.rect
#print Orient.blocks
#print Orient.hits
#print Orient.leftPlan
#print Orient.rightPlan
#print Orient.joinPlan
#print Orient.Gap
#print Orient.pairScore
#print Orient.target

#check Orient.mem_shift
#check Orient.shift_mono
#check Orient.shift_card
#check Orient.compress_card
#check Orient.compress_mono
#check Orient.mem_expand
#check Orient.shift_sub_expand
#check Orient.step_sub_expand
#check Orient.expand_lift
#check Orient.retained_row
#check Orient.erase_eq_cases
#check Orient.mem_product
#check Orient.mem_common
#check Orient.common_sub_product
#check Orient.lift_product
#check Orient.designated
#check Orient.shift_contains_erasure
#check Orient.deletable_shift
#check Orient.deletable_expand
#check Orient.Deletable.shift_preserves
#check Orient.Deletable.expand_preserves
#check Orient.run_deletable
#check Orient.run_down
#check Orient.all_subsets
#check Orient.covered_step
#check Orient.step_product
#check Orient.product_sub_compress
#check Orient.product_card
#check Orient.run_product_eq_common
#check Orient.common_card
#check Orient.Stable.shift
#check Orient.Stable.lower_iff
#check Orient.product_closed
#check Orient.product_stable
#check Orient.trace_mem
#check Orient.trace_surj
#check Orient.trace_iff
#check Orient.least_iff_trace
#check Orient.unique_code
#check Orient.recover
#check Orient.expansions_add_le
#check Orient.expand_card_le
#check Orient.run_card_le
#check Orient.common_capacity
#check Orient.example_closed
#check Orient.example_card
#check Orient.product_bool
#check Orient.common_bool
#check Orient.example_product_rows
#check Orient.example_product
#check Orient.example_common_rows
#check Orient.example_attain
#check Orient.Deletable.shift_fixed
#check Orient.Deletable.expand_fixed
#check Orient.shorten
#check Orient.example_upper
#check Orient.disj_eq
#check Orient.rect_iff
#check Orient.pair_mem
#check Orient.rect_card
#check Orient.rect_components
#check Orient.rect_closed
#check Orient.product_blocks
#check Orient.common_blocks
#check Orient.hits_left
#check Orient.hits_right
#check Orient.example_hits
#check Orient.expand_iff_insert
#check Orient.block_erase_left
#check Orient.block_erase_right
#check Orient.block_insert_left
#check Orient.block_insert_right
#check Orient.shift_rect_left
#check Orient.shift_rect_right
#check Orient.expand_rect_left
#check Orient.expand_rect_right
#check Orient.step_left
#check Orient.step_right
#check Orient.valid_cons
#check Orient.project_valid
#check Orient.join_valid
#check Orient.project_join
#check Orient.join_covers
#check Orient.run_blocks
#check Orient.common_factor
#check Orient.base_gap
#check Orient.Gap.next
#check Orient.tensor_gap
#check Orient.pair_compare
#check Orient.power_compare
#check Orient.diagonal
#check Orient.Gap.separates

#print axioms Orient.mem_shift
#print axioms Orient.shift_mono
#print axioms Orient.shift_card
#print axioms Orient.compress_card
#print axioms Orient.compress_mono
#print axioms Orient.mem_expand
#print axioms Orient.shift_sub_expand
#print axioms Orient.step_sub_expand
#print axioms Orient.expand_lift
#print axioms Orient.retained_row
#print axioms Orient.erase_eq_cases
#print axioms Orient.mem_product
#print axioms Orient.mem_common
#print axioms Orient.common_sub_product
#print axioms Orient.lift_product
#print axioms Orient.designated
#print axioms Orient.shift_contains_erasure
#print axioms Orient.deletable_shift
#print axioms Orient.deletable_expand
#print axioms Orient.Deletable.shift_preserves
#print axioms Orient.Deletable.expand_preserves
#print axioms Orient.run_deletable
#print axioms Orient.run_down
#print axioms Orient.all_subsets
#print axioms Orient.covered_step
#print axioms Orient.step_product
#print axioms Orient.product_sub_compress
#print axioms Orient.product_card
#print axioms Orient.run_product_eq_common
#print axioms Orient.common_card
#print axioms Orient.Stable.shift
#print axioms Orient.Stable.lower_iff
#print axioms Orient.product_closed
#print axioms Orient.product_stable
#print axioms Orient.trace_mem
#print axioms Orient.trace_surj
#print axioms Orient.trace_iff
#print axioms Orient.least_iff_trace
#print axioms Orient.unique_code
#print axioms Orient.recover
#print axioms Orient.expansions_add_le
#print axioms Orient.expand_card_le
#print axioms Orient.run_card_le
#print axioms Orient.common_capacity
#print axioms Orient.example_closed
#print axioms Orient.example_card
#print axioms Orient.product_bool
#print axioms Orient.common_bool
#print axioms Orient.example_product_rows
#print axioms Orient.example_product
#print axioms Orient.example_common_rows
#print axioms Orient.example_attain
#print axioms Orient.Deletable.shift_fixed
#print axioms Orient.Deletable.expand_fixed
#print axioms Orient.shorten
#print axioms Orient.example_upper
#print axioms Orient.disj_eq
#print axioms Orient.rect_iff
#print axioms Orient.pair_mem
#print axioms Orient.rect_card
#print axioms Orient.rect_components
#print axioms Orient.rect_closed
#print axioms Orient.product_blocks
#print axioms Orient.common_blocks
#print axioms Orient.hits_left
#print axioms Orient.hits_right
#print axioms Orient.example_hits
#print axioms Orient.expand_iff_insert
#print axioms Orient.block_erase_left
#print axioms Orient.block_erase_right
#print axioms Orient.block_insert_left
#print axioms Orient.block_insert_right
#print axioms Orient.shift_rect_left
#print axioms Orient.shift_rect_right
#print axioms Orient.expand_rect_left
#print axioms Orient.expand_rect_right
#print axioms Orient.step_left
#print axioms Orient.step_right
#print axioms Orient.valid_cons
#print axioms Orient.project_valid
#print axioms Orient.join_valid
#print axioms Orient.project_join
#print axioms Orient.join_covers
#print axioms Orient.run_blocks
#print axioms Orient.common_factor
#print axioms Orient.base_gap
#print axioms Orient.Gap.next
#print axioms Orient.tensor_gap
#print axioms Orient.pair_compare
#print axioms Orient.power_compare
#print axioms Orient.diagonal
#print axioms Orient.Gap.separates
