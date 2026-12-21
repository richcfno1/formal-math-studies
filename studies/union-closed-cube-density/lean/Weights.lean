import Transport
import Fibre
import Reindex
import Bound
import Stable

/-! # Single-root tests for a fixed weight vector -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

theorem edge_estimate (h : ClosedMap C) {a : Finset α → ℝ} (ha : Decr a) (i : α) :
    2 * (∑ s ∈ (univ.erase i).powerset,
      density C a (insert i s) * (gain C s i).card) ≤
      ∑ s ∈ (univ.erase i).powerset, (density C a s - density C a (insert i s)) := by
  have he := sum_le_sum (s := (univ.erase i).powerset) fun s _ => local_density h ha s i
  simp only [sum_add_distrib, ← mul_sum] at he
  rw [sum_sub_distrib]
  linarith only [he,reserve_le h ha i]

theorem weighted_rows (h : ClosedMap C) {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) (ht : Tests C l)
    {a : Finset α → ℝ} (ha : Decr a) :
    (∑ x ∈ rows C, a x * score l x) ≤ 0 := by
  rw [← density_sum h a (score l), expand_score h]
  simp only [mul_sub]
  rw [sum_sub_distrib, sub_nonpos]
  have hb := sum_le_sum (s := univ) (fun j _ =>
    root_boundary h hl ht j (density C a) (density_decr h ha))
  rw [pivot_swap h] at hb
  have he := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (edge_estimate h ha i) (hl i))
  simp only [mul_left_comm (l _) (2 : ℝ), ← mul_sum] at he ⊢
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans he

/-- A fixed nonnegative weight vector passes the stable-family test
if and only if it passes all upper subfamilies for each missing point. -/
theorem single_root_iff (h : ClosedMap C) {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) :
    StableCheck C l ↔ Tests C l := by
  exact ⟨necessary h, fun ht => sufficient_from_decr h ht
    fun _ hd hd' _ ha => weighted_rows hd hl hd' ha⟩

end
end Trigger
