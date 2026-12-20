import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace HalfTurn
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y : V}

/-- Unvisited set s. Take any outgoing edge to a fresh vertex and mark it. -/
def P (E : V → V → Prop) (x : V) (s : Finset V) : Prop :=
  ∀ y, E x y → y ∈ s → ¬ P E y (s.erase y)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (by assumption)

def wins (E : V → V → Prop) (y : V) (s : Finset V) : Prop :=
  y ∈ s ∧ P E y (s.erase y)

def Targets (E : V → V → Prop) (x y z : V) : Prop :=
  ∀ u, E x u ↔ u = y ∨ u = z

variable {z : V}

theorem options (h : Targets E x y z) :
    P E x s ↔ ¬ wins E y s ∧ ¬ wins E z s := by
  rw [P]
  unfold wins
  unfold Targets at h
  simp only [h]
  grind

theorem forced (h : Targets E x y z) (a : y ∈ s) (b : z ∉ s) :
    P E x s ↔ ¬ P E y (s.erase y) := by
  rw [options h]
  simp [wins,a,b]

theorem reverse_forced (h : Targets E x y z) (a : y ∉ s) (b : z ∈ s) :
    P E x s ↔ ¬ P E z (s.erase z) := by
  rw [options h]
  simp [wins,a,b]

theorem terminal (h : Targets E x y z) (a : y ∉ s) (b : z ∉ s) : P E x s := by
  rw [options h]
  simp [wins,a,b]

def start [Fintype V] (E : V → V → Prop) (x : V) := P E x (univ.erase x)

variable {c : ℕ} {w : Bool} {F : ℕ → Bool → V}

/-- Two vertices per column. The final forward edge flips the bit iff w. -/
structure Ladder (E : V → V → Prop) (c : ℕ) (w : Bool) (F : ℕ → Bool → V) : Prop where
  inj : ∀ {i j b d}, i < c → j < c → F i b = F j d → i = j ∧ b = d
  base : ∀ b, Targets E (F 0 b) (F 1 b) (F (c-1) (!(b ^^ w)))
  mid : ∀ i b, 0 < i → i+1 < c →
      Targets E (F i b) (F (i+1) b) (F (i-1) (!b))
  last : ∀ b, Targets E (F (c-1) b) (F 0 (b ^^ w)) (F (c-2) (!b))

omit [DecidableEq V] in
theorem Ladder.ne (L : Ladder E c w F) {i j : ℕ} {b d : Bool}
    (a : i < c) (z : j < c) (e : i ≠ j ∨ b ≠ d) : F i b ≠ F j d := by
  intro h
  have := L.inj a z h
  grind

/-- At column i. Column zero has
only its true bit left. Future columns are untouched. -/
structure Front (F : ℕ → Bool → V) (c i : ℕ) (b : Bool) (s : Finset V) : Prop where
  lo : 3 ≤ i
  hi : i < c
  home : F 0 true ∈ s
  home0 : F 0 false ∉ s
  current : F i b ∉ s
  twin : F i (!b) ∈ s
  prev : F (i-1) b ∉ s
  prev2 : F (i-2) b ∉ s
  future : ∀ j, i < j → j < c → ∀ d, F j d ∈ s

end
end HalfTurn
