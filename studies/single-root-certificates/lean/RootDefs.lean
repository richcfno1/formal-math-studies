import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Closure families and tests with one distinguished missing point -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

def score (l : α → ℝ) (s : Finset α) : ℝ :=
  2 * (∑ i ∈ s, l i) - ∑ i : α, l i

def upperOn (V : Finset α) (E : Finset (Finset α)) : Prop :=
  ∀ s ∈ E, ∀ t ∈ V.powerset, s ⊆ t → t ∈ E

def Tests (C : Finset α → Finset α) (l : α → ℝ) : Prop :=
  ∀ j : α, ∀ A ⊆ event C j, upperOn (univ.erase j) A → 0 ≤ ∑ s ∈ A, score l s

def StableCheck (C : Finset α → Finset α) (l : α → ℝ) : Prop :=
  ∀ H : Finset (Finset α), (∀ x ∈ H, ∀ y ∈ H, x ∩ y ∈ H) →
    (∀ x ∈ H, ∀ y ∈ rows C, x ∩ y ∈ H) → (∑ s ∈ H, score l s) ≤ 0

def Decr (a : Finset α → ℝ) : Prop :=
  (∀ s, 0 ≤ a s) ∧ (∀ s t, s ⊆ t → a t ≤ a s)

end
end Trigger
