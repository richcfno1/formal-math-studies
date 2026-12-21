import Model

/-! # Loss of flags along a single deletion -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

theorem flag_mem (j : α) (s : Finset α) :
    j ∈ flags C s ↔ j ∈ C (before s (C s) j) := by
  simp [flags,marks]

theorem flag_mono (h : ClosedMap C) {s t : Finset α} (hst : s ⊆ t) :
    flags C s ⊆ flags C t := by
  intro j hj
  rw [flag_mem] at hj ⊢
  apply h.2.1 _ _ _ hj
  exact union_subset_union (filter_subset_filter _ hst) (filter_subset_filter _ (h.2.1 _ _ hst))

theorem flag_sub (h : ClosedMap C) (s : Finset α) : flags C s ⊆ C s := by
  intro j hj
  rw [flag_mem] at hj
  have hsub : before s (C s) j ⊆ C s :=
    union_subset (Subset.trans (filter_subset _ _) (h.1 s)) (filter_subset _ _)
  simpa only [h.2.2 s] using h.2.1 _ _ hsub hj

theorem flag_zero (h : ClosedMap C) {j : α} {s : Finset α} (hj : j ∉ s) :
    j ∈ flags C s ↔ j ∈ C s := by
  refine ⟨fun he => flag_sub h s he, ?_⟩
  intro he
  rw [flag_mem]
  apply h.2.1 _ _ _ he
  intro i hi
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => hj (e ▸ hi)) with lt|gt
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,lt⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h.1 s hi,gt⟩))

theorem weight_pos (C : Finset α → Finset α) (s : Finset α) : 0 < wt C s := by
  unfold wt
  positivity

theorem weight_anti (h : ClosedMap C) (s t : Finset α) (hs : s ⊆ t) :
    wt C t ≤ wt C s := by
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card (flag_mono h hs)))

def loss (C : Finset α → Finset α) (s : Finset α) (i : α) : Finset α :=
  flags C s \ flags C (s.erase i)

/-- If a bit destroys its own flag, a strictly later flag also disappears. -/
theorem later (h : ClosedMap C) {s : Finset α} {j : α} (hj : j ∈ loss C s j) :
    ∃ k ∈ loss C s j, j < k := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  rw [flag_mem] at a b
  by_contra! he
  apply b
  apply h.2.1 _ _ _ a
  intro k hk
  rcases mem_union.mp hk with l|r
  · obtain ⟨hm,lt⟩ := mem_filter.mp l
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_erase.mpr ⟨lt.ne,hm⟩,lt⟩))
  · obtain ⟨hm,gt⟩ := mem_filter.mp r
    refine mem_union.mpr (.inr (mem_filter.mpr ⟨?_,gt⟩))
    by_contra no
    have nk : k ∉ s := fun m => no (h.1 _ (mem_erase.mpr ⟨gt.ne',m⟩))
    exact (he k (mem_sdiff.mpr ⟨(flag_zero h nk).2 hm, fun d => no (flag_sub h _ d)⟩)).not_gt gt

end
end Trigger
