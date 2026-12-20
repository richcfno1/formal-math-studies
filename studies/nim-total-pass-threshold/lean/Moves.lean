import Nim

namespace PassThreshold
noncomputable section
open scoped Classical

variable {m n a b t : ℕ} {X Y : List ℕ} {p q : Bool}

variable {g : List ℕ → Prop}

/-- The flag is true until either player uses the shared pass.
The predicate g describes the positions where passing is permitted. -/
def Legal (g : List ℕ → Prop) (X : List ℕ) (p : Bool) (Y : List ℕ) (q : Bool) : Prop :=
  (Cut X Y ∧ q = p) ∨
  (p = true ∧ q = false ∧ X = Y ∧ g X)

theorem Legal.lt (h : Legal g X p Y q) : Y.sum + q.toNat < X.sum + p.toNat := by
  rcases h with ⟨c, rfl⟩ | ⟨rfl, rfl, rfl, _⟩
  · have := c.sum_lt
    omega
  · simp

theorem Legal.len (h : Legal g X p Y q) : Y.length = X.length := by
  rcases h with ⟨c, _⟩ | ⟨_, _, rfl, _⟩
  · exact c.len
  · rfl

/-- A normal-play losing position has no losing option. -/
def Lost (g : List ℕ → Prop) (X : List ℕ) (p : Bool) : Prop :=
  ∀ (Y : List ℕ) (q : Bool), Legal g X p Y q → ¬ Lost g Y q
termination_by X.sum + p.toNat
decreasing_by exact Legal.lt (by assumption)

theorem Lost_iff : Lost g X p ↔ ∀ Y q, Legal g X p Y q → ¬ Lost g Y q := by
  rw [Lost]

end
end PassThreshold
