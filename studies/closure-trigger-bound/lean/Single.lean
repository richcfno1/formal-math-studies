import Charge

/-! # Ordered flags for closures with least generators -/

namespace Trigger
open Finset

variable {α : Type} [LinearOrder α]

/-- Each closed set has a generator contained in every generator of that set. -/
def HasCore (C : Finset α → Finset α) : Prop :=
  ∀ x, C x = x → ∃ m : Finset α, C m = x ∧ ∀ t, C t = x → m ⊆ t

variable [Fintype α] {C : Finset α → Finset α}

theorem mark_of_erased (h : ClosedMap C) {s : Finset α} {j : α}
    (he : j ∈ C (s.erase j)) : j ∈ flags C s :=
  flag_mono h (erase_subset j s) ((flag_zero h (notMem_erase j s)).mpr he)

/-- With least generators, a point is flagged exactly when its deletion
still leaves enough information to recover it, regardless of the order. -/
theorem core_flag (h : ClosedMap C) (hc : HasCore C) (s : Finset α) (j : α) :
    j ∈ flags C s ↔ j ∈ C (s.erase j) := by
  refine ⟨fun hj => ?_, mark_of_erased h⟩
  obtain ⟨m, hm, hmin⟩ := hc (C s) (h.2.2 s)
  have hb : before s (C s) j ⊆ (C s).erase j := by
    intro k hk
    rcases mem_union.mp hk with hl | hr
    · obtain ⟨hk', hlt⟩ := mem_filter.mp hl
      exact mem_erase.mpr ⟨hlt.ne, h.1 s hk'⟩
    · obtain ⟨hk', hgt⟩ := mem_filter.mp hr
      exact mem_erase.mpr ⟨hgt.ne', hk'⟩
  have hj' : j ∈ C ((C s).erase j) := h.2.1 _ _ hb ((flag_mem j s).mp hj)
  have he : C ((C s).erase j) = C s := by
    refine Subset.antisymm ?_ ?_
    · simpa only [h.2.2 s] using h.2.1 _ _ (erase_subset j (C s))
    · intro k hk
      by_cases hkj : k = j
      · exact hkj.symm ▸ hj'
      exact h.1 _ (mem_erase.mpr ⟨hkj, hk⟩)
  have hm' : m ⊆ s.erase j := subset_erase.mpr
    ⟨hmin s rfl, notMem_mono (hmin _ he) (notMem_erase _ _)⟩
  have hsub := h.2.1 _ _ hm'
  rw [hm] at hsub
  exact hsub (flag_sub h s hj)

end Trigger
