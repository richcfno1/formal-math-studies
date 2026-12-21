import Split
import TenthDefs

/-! # Unions and coordinate counts across the two slices -/

namespace Trigger
open Finset

variable {α : Type} [LinearOrder α] {V : Finset α}
    {B R G : Finset (Finset α)} {j : α}

/-- A lower row can be joined to any row of the link. -/
theorem cross_union (hc : UC G) (hj : j ∈ V) :
    ∀ x ∈ under (V.erase j) G, ∀ y ∈ link (under V G) j,
      x ∪ y ∈ link (under V G) j := by
  intro x hx y hy
  obtain ⟨hxG, hxV⟩ := mem_filter.mp hx
  have hyV := mem_powerset.mp (slice_high V G j hy)
  have hsub := union_subset hxV hyV
  have hv := insert_subset hj (subset_erase.mp hsub).1
  refine mem_image.mpr ⟨insert j (x ∪ y), mem_filter.mpr
    ⟨mem_filter.mpr ⟨?_, hv⟩, mem_insert_self _ _⟩, erase_insert (subset_erase.mp hsub).2⟩
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨hz', hjz⟩ := mem_filter.mp hz
  have he : insert j (x ∪ z.erase j) = x ∪ z := by
    rw [← union_insert, insert_erase hjz]
  rw [he]
  exact hc x hxG z (mem_filter.mp hz').1

/-- Every surviving column keeps its entire count. Its deficit is
therefore bounded by the sum of deficits away from the split column. -/
theorem column_budget [Fintype α] (hc : ∀ i : α, 2 * col G i - (G.card : ℝ) ≤ 0)
    (j : α) :
    let V := (univ : Finset α)
    let R := under (V.erase j) G
    let B := link (under V G) j
    let η := -(mass V G - (2 * col G j - (G.card : ℝ)))
    ∀ i ∈ V.erase j, (R.card : ℝ) + B.card - η ≤ 2 * (col R i + col B i) := by
  intro V R B η i hi
  have hij : i ≠ j := (mem_erase.mp hi).1
  have hf : under V G = G := by
    ext s
    simp [under, V]
  have hr : R = G.filter (fun s => j ∉ s) := by
    unfold R
    rw [← slice_low V G j, hf]
  have hb : B = link G j := by unfold B; rw [hf]
  have he : (R.card : ℝ) + B.card = G.card := by
    rw [hr, hb, slice_size, add_comm, ← Nat.cast_add, card_filter_add_card_filter_not]
  have hlow : R.filter (fun s => i ∈ s) = (G.filter fun s => i ∈ s).filter (fun s => j ∉ s) := by
    rw [hr, filter_comm]
  have hhigh : B.filter (fun s => i ∈ s) = link (G.filter fun s => i ∈ s) j := by
    rw [hb, link, filter_image, link]
    congr 1
    ext s
    simp [hij, and_comm, and_left_comm]
  have hcol : col R i + col B i = col G i := by
    rw [col, col, col, hlow, hhigh, slice_size, add_comm, ← Nat.cast_add,
      card_filter_add_card_filter_not]
  let d (k : α) := 2 * col G k - (G.card : ℝ)
  have hη : -η = ∑ k ∈ V.erase j, d k := by
    rw [sum_erase_eq_sub (mem_univ j)]
    unfold η V
    rw [neg_neg, mass_columns]
    rfl
  have hle : (∑ k ∈ V.erase j, d k) ≤ d i := by
    rw [← add_sum_erase _ d hi]
    exact add_le_of_nonpos_right (sum_nonpos fun k _ => hc k)
  rw [he, hcol]
  unfold d at hle hη
  linarith only [hle, hη]

end Trigger
