import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Finset
namespace Zigzag
noncomputable section

/-- Positions of rightward steps of length two, separately numbered
within the two alternating signs. The bit chooses the starting sign. -/
abbrev Mask := Bool × Finset ℕ × Finset ℕ

def a (i : ℕ) := (i+1)/2
def b (i : ℕ) := i/2

def width (i : ℕ) (p : Mask) : ℕ := i + p.2.1.card + p.2.2.card

def altitude (i : ℕ) (p : Mask) : ℤ :=
  (if p.1 then 1 else -1) *
  ((2 * (a i : ℤ) - p.2.1.card) - (2 * (b i : ℤ) - p.2.2.card))

def signs (i : ℕ) : Finset Bool := if i = 0 then {true} else {true,false}

/-- All grand zigzag paths of i steps ending at (n,0). -/
def paths (n i : ℕ) : Finset Mask :=
  (signs i ×ˢ ((range (a i)).powerset ×ˢ (range (b i)).powerset)).filter
    fun p => width i p = n ∧ altitude i p = 0

def W (n i : ℕ) : ℝ := (paths n i).card
def mass (n : ℕ) : ℝ := ∑ i ∈ range (n+1), W n i
def avg (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (n+1), W n i * f i) / mass n
def expectedSteps (n : ℕ) := avg n fun i => i

theorem paths_iff {n i : ℕ} {p : Mask} :
    p ∈ paths n i ↔ p.1 ∈ signs i ∧
      p.2.1 ⊆ range (a i) ∧ p.2.2 ⊆ range (b i) ∧
      i + p.2.1.card + p.2.2.card = n ∧
      2 * a i + p.2.2.card = 2 * b i + p.2.1.card := by
  rcases p with ⟨(_|_),X,Y⟩ <;>
    simp [paths, width, altitude, sub_eq_zero, and_assoc] <;>
    omega

theorem W_nonneg (n i : ℕ) : 0 ≤ W n i := Nat.cast_nonneg _

theorem support {n i : ℕ} (h : W n i ≠ 0) :
    i ≤ n ∧ n ≤ 2*i ∧ n%2 = i%2 := by
  have hx : 0 < (paths n i).card := Nat.pos_of_ne_zero (by
    intro hx
    exact h (by simp [W,hx]))
  obtain ⟨p,hp⟩ := card_pos.mp hx
  obtain ⟨_,hu,hv,he,hg⟩ := paths_iff.mp hp
  have h1 := card_le_card hu
  have h2 := card_le_card hv
  rw [card_range] at h1 h2
  simp only [a,b] at h1 h2 hg
  omega

theorem W_small {n i : ℕ} (h : 2*i < n) : W n i = 0 := by
  by_contra H
  exact h.not_ge (support H).2.1

end
end Zigzag
