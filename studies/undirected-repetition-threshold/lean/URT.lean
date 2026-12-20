import URT.Large
import URT.Small
import URT.Lower
import URT.Literal

namespace URT

theorem upper (k : Nat) (hk : 4 ≤ k) : Upper k := by
  by_cases h : k ≤ 21
  · exact small_upper k hk h
  · exact large_upper k (by omega)

theorem sharp (k : Nat) (hk : 4 ≤ k) :
    (∃ u : Nat → Fin k, ∀ i p r, 0 < r → r ≤ p →
      (Fwd u i p r ∨ Rev u i p r) → (k-2)*r ≤ p) ∧
    (∀ u : Nat → Fin k, ∃ i p r, 0 < r ∧ r ≤ p ∧
      (Fwd u i p r ∨ Rev u i p r) ∧ p ≤ (k-2)*r) :=
  ⟨upper k hk, lower k hk⟩

end URT
