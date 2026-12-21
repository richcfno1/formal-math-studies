import IsoSlices
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The change in the pivotal toll under a coordinate split -/

namespace Trigger
open Finset

variable {α : Type} [LinearOrder α]

theorem pv_lowerEvent (E : Finset (Finset α)) {i : α} {s : Finset α} (hi : i ∉ s) :
    pv E s = pv (lowerEvent E i) s := by
  ext j
  simp [pv, in_lowerEvent, hi]

theorem pv_upperEvent (E : Finset (Finset α)) {i : α} {s : Finset α} (hi : i ∉ s) :
    pv E (insert i s) =
      if s ∈ lowerEvent E i then pv (upperEvent E i) s
      else insert i (pv (upperEvent E i) s) := by
  ext j
  by_cases hj : j = i
  · subst j
    by_cases hs : s ∈ E <;> simp [pv, in_lowerEvent, hs, hi]
  · by_cases hs : s ∈ lowerEvent E i <;>
      simp [pv, hs, hj, erase_insert_of_ne (Ne.symm hj), in_upperEvent, hi]

theorem toll_step (k : ℕ) : toll k + 1 ≤ toll (k + 1) := by
  by_cases h : k = 0
  · simp [toll, h]
  · simp [toll, h]

theorem upper_toll_step (E : Finset (Finset α)) (w : Finset α → ℝ)
    (hw : ∀ s, 0 ≤ w s) {i : α} {s : Finset α} (hi : i ∉ s) :
    w (insert i s) * toll (pv (upperEvent E i) s).card +
      (if s ∉ lowerEvent E i then w (insert i s) else 0) ≤
    w (insert i s) * toll (pv E (insert i s)).card := by
  rw [pv_upperEvent E hi]
  by_cases h : s ∈ lowerEvent E i
  · simp [h]
  · have hx : i ∉ pv (upperEvent E i) s := fun h => hi (mem_filter.mp h).1
    rw [ite_eq_left h, ite_eq_right h, card_insert_of_notMem hx]
    simpa only [mul_add, mul_one] using
      mul_le_mul_of_nonneg_left (toll_step (pv (upperEvent E i) s).card) (hw (insert i s))

/-- The new coordinate costs at least one on the upper slice outside the
lower one. The other pivotal coordinates are inherited from the two slices. -/
theorem split_toll (E : Finset (Finset α)) (i : α) (w : Finset α → ℝ)
    (hw : ∀ s, 0 ≤ w s) :
    (∑ s ∈ lowerEvent E i, w s * toll (pv (lowerEvent E i) s).card) +
      (∑ s ∈ upperEvent E i, w (insert i s) * toll (pv (upperEvent E i) s).card) +
      (∑ s ∈ upperEvent E i \ lowerEvent E i, w (insert i s)) ≤
    ∑ s ∈ E, w s * toll (pv E s).card := by
  rw [event_sum_split E i, add_assoc, sdiff_eq_filter, sum_filter, ← sum_add_distrib]
  apply add_le_add
  · apply sum_le_sum
    intro s hs
    rw [pv_lowerEvent E (in_lowerEvent.mp hs).2]
  · exact sum_le_sum fun _ hs => upper_toll_step E w hw (in_upperEvent.mp hs).2

theorem split_weight {E : Finset (Finset α)} {i : α}
    (h : lowerEvent E i ⊆ upperEvent E i) (w : Finset α → ℝ)
    (ha : ∀ s t, s ⊆ t → w t ≤ w s) :
    (∑ s ∈ upperEvent E i, w (insert i s)) - (∑ s ∈ lowerEvent E i, w s) ≤
      ∑ s ∈ upperEvent E i \ lowerEvent E i, w (insert i s) := by
  rw [sum_sdiff_eq_sub h]
  exact sub_le_sub_left (sum_le_sum fun s _ => ha s (insert i s) (subset_insert i s)) _

end Trigger
