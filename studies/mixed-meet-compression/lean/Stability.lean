import Shifts

namespace Orient
open Finset

variable {I : Type} [DecidableEq I]

/-- Intersecting a row of H with any row of D keeps it in H. -/
def Stable (D H : Family I) : Prop :=
  ∀ x ∈ H, ∀ z ∈ D, x ∩ z ∈ H

theorem Stable.shift (i : I) {D H : Family I} (h : Stable D H) :
    Stable D (Orient.shift i H) := by
  intro x hx z hz
  rw [mem_shift] at hx ⊢
  rcases hx with ⟨hx,he⟩ | ⟨hi,hx⟩
  · exact Or.inl ⟨h x hx z hz, by rw [← erase_inter]; exact h _ he z hz⟩
  · have h₀ : i ∉ x ∩ z := fun hi' => hi (mem_inter.mp hi').1
    have ht := h _ hx z hz
    by_cases hiz : i ∈ z
    · rw [insert_inter_of_mem hiz] at ht
      exact Or.inr ⟨h₀,ht⟩
    · rw [insert_inter_of_notMem hiz] at ht
      exact Or.inl ⟨ht, by rw [erase_eq_of_notMem h₀]; exact ht⟩

/-- A row cannot enter a member of D for the first time during a shift.
Its intersection with that member would already block the move. -/
theorem Stable.lower_iff {D H : Family I} (h : Stable D H) (i : I)
    {x z : Finset I} (hx : x ∈ H) (hz : z ∈ D) :
    lower i H x ⊆ z ↔ x ⊆ z := by
  by_cases he : x.erase i ∈ H
  · rw [lower, ite_eq_left he]
  rw [lower, ite_eq_right he]
  refine ⟨fun hs => ?_, fun hs => (erase_subset i x).trans hs⟩
  have hi : i ∈ z := by
    by_contra hn
    have h₀ : i ∉ x ∩ z := fun hi' => hn (mem_inter.mp hi').2
    have ht := inter_eq_left.mpr hs
    rw [erase_inter, erase_eq_of_notMem h₀] at ht
    exact he (ht ▸ h x hx z hz)
  intro j hj
  rcases eq_or_ne j i with rfl | hji
  · exact hi
  · exact hs (mem_erase.mpr ⟨hji,hj⟩)

end Orient
