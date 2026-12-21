import Law

/-! # Summing the discrepancy over all positions -/

namespace Trigger

open Finset

variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

/-- Pair each subset missing a position with the set obtained by adding it. -/
theorem split_cube (j : α) (f : Finset α → ℝ) :
    (∑ s : Finset α, f s) = ∑ t ∈ (univ.erase j).powerset, (f t + f (insert j t)) := by
  have h := law_split (univ.erase j) (notMem_erase j univ) f
  rwa [insert_erase (mem_univ j), powerset_univ] at h

/-- A missing position contributes an extra occurrence precisely when
its closure contains that position. -/
theorem position_deficit (h : ClosedMap C) (a : Finset α → ℝ) (j : α) :
    (∑ s : Finset α, mass C a s * (2 * bit (C s) j - 1)) =
      (∑ s : Finset α, mass C a s * bit (flags C s) j) -
      (∑ s : Finset α, if j ∈ s then mass C a (s.erase j) - mass C a s else 0) := by
  rw [balanced h a j, split_cube j, split_cube j]
  unfold event
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hj : j ∉ t := (subset_erase.mp (mem_powerset.mp ht)).2
  have hc : j ∈ C (insert j t) := h.1 _ (mem_insert_self _ _)
  by_cases hb : j ∈ C t <;> simp [bit, hj, hc, hb, erase_insert hj] <;> ring

theorem sum_bits (x : Finset α) : (∑ j : α, bit x j) = (x.card : ℝ) := by
  unfold bit
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp

/-- The signed total has the same decomposition for any real row weights. -/
theorem total_deficit (h : ClosedMap C) (a : Finset α → ℝ) :
    (∑ x ∈ rows C, a x * (2 * (x.card : ℝ) - (Fintype.card α : ℝ))) =
      ∑ j : α, ((∑ s : Finset α, mass C a s * bit (flags C s) j) -
        (∑ s : Finset α, if j ∈ s then mass C a (s.erase j) - mass C a s else 0)) := by
  simp only [← position_deficit h a]
  rw [sum_comm, ← mass_identity h (fun x => a x * (2 * (x.card : ℝ) - (Fintype.card α : ℝ)))]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_bits]
  simp [mass, mul_assoc]

end Trigger
