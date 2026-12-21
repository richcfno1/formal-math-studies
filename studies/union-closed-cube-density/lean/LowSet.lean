import TenthDefs

/-! # Subtracting two levels of the weight -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] {V : Finset α} {B : Finset (Finset α)}

theorem low_upper (hu : UC B) (V : Finset α) (k : ℕ) :
    upperOn V (lowSet V B k) := by
  intro s hs t ht hst
  obtain ⟨h,hm⟩ := mem_filter.mp hs
  obtain ⟨x,hx,hxs⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,x,hx,hxs.trans hst⟩,
    (card_le_card (basin_mono hu h hst)).trans hm⟩

theorem square_low_card (V : Finset α) (B : Finset (Finset α)) :
    (squareSet V B).card + (lowSet V B 3).card ≤ (Up V B).card := by
  have hd : Disjoint (squareSet V B) (lowSet V B 3) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨A,_,ha,e⟩ := (mem_filter.mp hy).2
    have h := (mem_filter.mp hz).2
    rw [e,card_powerset,ha] at h
    contradiction
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem low_order (V : Finset α) (B : Finset (Finset α)) :
    (lowSet V B 2).card ≤ (lowSet V B 3).card := by
  refine card_le_card fun y hy => ?_
  obtain ⟨h,a⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h,le_trans a (by decide)⟩

end
end Trigger
