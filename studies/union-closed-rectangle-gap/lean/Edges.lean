import Blocks

/-! # Unpaired rows in each direction -/

namespace Rectangle
open Finset
open scoped symmDiff

variable {α : Type} [LinearOrder α] {G : Finset (Finset α)} {i : α}

def pairs (G : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  G.filter fun x => i ∉ x ∧ insert i x ∈ G

theorem pairs_subset (hg : Weak G) (i : α) :
    pairs G i ⊆ Rectangle.support G {i} := by
  intro x hx
  obtain ⟨hx,hi,_⟩ := mem_filter.mp hx
  have h := weak_sdiff_mem hg i hx
  rwa [sdiff_singleton_eq_erase, erase_eq_of_notMem hi] at h

theorem pairs_mem {x : Finset α} :
    x ∈ rectangle (pairs G i) {i} ↔ x ∈ G ∧ x ∆ {i} ∈ G := by
  have hd : ∀ y ∈ pairs G i, Disjoint y {i} := by
    intro y hy
    exact disjoint_singleton_right.mpr (mem_filter.mp hy).2.1
  rw [rectangle_mem hd, pairs, mem_filter, sdiff_singleton_eq_erase]
  by_cases hi : i ∈ x
  · have he : x ∆ {i} = x.erase i := by
      rw [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hi),
        union_empty, sdiff_singleton_eq_erase]
    simp only [he, insert_erase hi, notMem_erase, not_false_eq_true, true_and, and_comm]
  · have he : x ∆ {i} = insert i x := by
      rw [Finset.symmDiff_def, sdiff_singleton_eq_erase, erase_eq_of_notMem hi,
        sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hi), union_comm, singleton_union]
    simp only [he, erase_eq_of_notMem hi, hi, not_false_eq_true, true_and]

theorem unpaired_eq (G : Finset (Finset α)) (i : α) :
    (G.filter fun x => x ∆ {i} ∉ G) = G ∆ rectangle (pairs G i) {i} := by
  ext x
  rw [mem_filter, Finset.symmDiff_def G, mem_union, mem_sdiff, mem_sdiff, pairs_mem]
  tauto

/-- At least four rows cannot be paired by toggling the given coordinate. -/
theorem four_unpaired (hg : Least G) (i : α) :
    4 ≤ (G.filter fun x => x ∆ {i} ∉ G).card := by
  have ht := singleton_nonempty i
  have hm := least_big hg
  have hn : Even ((2:ℕ) ^ ({i} : Finset α).card) :=
    Nat.even_pow.mpr ⟨by decide, (card_pos.mpr ht).ne'⟩
  have hl := table_strict (section_table hg hm ht (singleton_support hg i))
    (by simp only [card_singleton, pow_one]; omega) (pairs_subset hg.1 i)
  have hb := even_gap (least_even hg) hn hl
  have hd : ∀ x ∈ pairs G i, Disjoint x {i} :=
    fun _ hx => support_disjoint (pairs_subset hg.1 i hx)
  rw [← distance_eq hd, ← unpaired_eq, card_singleton, pow_one] at hb
  omega

end Rectangle
