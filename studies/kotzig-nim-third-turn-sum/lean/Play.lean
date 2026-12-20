import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace ThirdTurn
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

theorem terminal (h : Targets E x y z) (a : y ∉ s) (b : z ∉ s) : P E x s := by
  rw [options h]
  simp [wins,a,b]

def start [Fintype V] (E : V → V → Prop) (x : V) := P E x (univ.erase x)

theorem jump (h : E x y) (hv : y ∈ s) (hp : P E y (s.erase y)) : ¬ P E x s := by
  rw [P]
  exact fun a => a y h hv hp

theorem branch (h : Targets E x y z)
    (a : y ∈ s → ¬ P E y (s.erase y))
    (b : z ∈ s → ¬ P E z (s.erase z)) : P E x s := by
  rw [options h]
  exact ⟨fun hv => a hv.1 hv.2,fun hv => b hv.1 hv.2⟩

end
end ThirdTurn
