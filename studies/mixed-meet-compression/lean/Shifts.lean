import Operations

namespace Orient
open Finset

variable {I J : Type} [DecidableEq I]

/-- A shifted row either stays in place with its deletion present,
or is the deletion of an original row containing the coordinate. -/
theorem mem_shift (i : I) (F : Family I) (z : Finset I) :
    z ∈ shift i F ↔ (z ∈ F ∧ z.erase i ∈ F) ∨ (i ∉ z ∧ insert i z ∈ F) := by
  rw [shift, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h : x.erase i ∈ F
    · rw [lower, ite_eq_left h]
      exact Or.inl ⟨hx,h⟩
    · have hi : i ∈ x := by
        by_contra hi
        exact h ((erase_eq_of_notMem hi).symm ▸ hx)
      rw [lower, ite_eq_right h, insert_erase hi]
      exact Or.inr ⟨notMem_erase _ _,hx⟩
  · rintro (⟨hz,he⟩ | ⟨hi,hz⟩)
    · exact ⟨z,hz,ite_eq_left he⟩
    · by_cases h : z ∈ F
      · exact ⟨z,h,ite_eq_left (by rwa [erase_eq_of_notMem hi])⟩
      · exact ⟨insert i z,hz,by rw [lower, erase_insert hi, ite_eq_right h]⟩

theorem shift_mono (i : I) {F G : Family I} (h : F ⊆ G) :
    shift i F ⊆ shift i G := by
  intro z hz
  rw [mem_shift] at hz ⊢
  rcases hz with ⟨hz,he⟩ | ⟨hi,hz⟩
  · exact Or.inl ⟨h hz,h he⟩
  · exact Or.inr ⟨hi,h hz⟩

theorem shift_card (i : I) (F : Family I) : (shift i F).card = F.card := by
  let restore := fun z : Finset I => if z ∈ F then z else insert i z
  have inv (x : Finset I) (hx : x ∈ F) : restore (lower i F x) = x := by
    by_cases h : x.erase i ∈ F
    · rw [lower, ite_eq_left h]
      exact ite_eq_left hx
    · have hi : i ∈ x := by
        by_contra hi
        exact h ((erase_eq_of_notMem hi).symm ▸ hx)
      rw [lower, ite_eq_right h]
      exact (ite_eq_right h).trans (insert_erase hi)
  apply card_image_of_injOn
  intro x hx y hy he
  exact (inv x hx).symm.trans ((congrArg restore he).trans (inv y hy))

theorem compress_card (D : Family I) (s : Schedule I J) :
    (compress D s).card = D.card := by
  induction s generalizing D with
  | nil => rfl
  | cons t s ih =>
    change (compress (shift t.1 D) s).card = D.card
    rw [ih, shift_card]

theorem compress_mono (s : Schedule I J) {F G : Family I} (h : F ⊆ G) :
    compress F s ⊆ compress G s := by
  induction s generalizing F G with
  | nil => exact h
  | cons t s ih => exact ih (shift_mono t.1 h)

end Orient
