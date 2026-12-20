import Std

namespace URT

def Fwd {α : Type} (u : Nat → α) (i p r : Nat) : Prop :=
  ∀ j, j < r → u (i+j) = u (i+p+j)

def Rev {α : Type} (u : Nat → α) (i p r : Nat) : Prop :=
  ∀ j, j < r → u (i+j) = u (i+p+(r-1-j))

def Safe {k : Nat} (u : Nat → Fin k) : Prop :=
  ∀ i p r, 0 < r → r ≤ p → (Fwd u i p r ∨ Rev u i p r) → (k-2)*r ≤ p

def Upper (k : Nat) : Prop := ∃ u : Nat → Fin k, Safe u

def Lower (k : Nat) : Prop := ∀ u : Nat → Fin k,
  ∃ i p r, 0 < r ∧ r ≤ p ∧ (Fwd u i p r ∨ Rev u i p r) ∧ p ≤ (k-2)*r

end URT
