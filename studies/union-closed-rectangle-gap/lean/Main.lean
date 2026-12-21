import Patterns
import AllBases
import Sharp

/-! # The reduction with both distance obstructions imposed simultaneously -/

namespace Rectangle
open Finset
open scoped symmDiff

variable {α : Type} [LinearOrder α]

/-- On the same point type, a counterexample exists exactly when a
smallest weak family exists with all the stated restrictions. -/
theorem obstruction_iff :
    (∃ F : Finset (Finset α), Bad F) ↔
    ∃ G : Finset (Finset α), Least G ∧ Even G.card ∧
      (∀ i : α, 4 ≤ (G.filter fun x => x ∆ {i} ∉ G).card) ∧
      (∀ (Q : Finset (Finset α)) (T : Finset α), T.Nonempty → ∅ ∉ Q →
        (∀ x ∈ Q, Disjoint x T) → 2 ≤ Q.card →
        2 ^ T.card + 2 ≤ (G ∆ rectangle Q T).card) ∧
      (∀ (Q : Finset (Finset α)) (T : Finset α), T.Nonempty →
        2 * Rectangle.count G T ∅ ≤ 2 ^ T.card → (∀ x ∈ Q, Disjoint x T) →
        min G.card (2 ^ T.card + 2) ≤ (G ∆ rectangle Q T).card) := by
  rw [subproblem_iff]
  exact ⟨fun ⟨G,h⟩ => ⟨G,h,least_even h,four_unpaired h,
    fun _ _ => rectangle_gap h,fun _ _ => all_bases h⟩,
    fun ⟨G,h,_⟩ => ⟨G,h⟩⟩

end Rectangle
