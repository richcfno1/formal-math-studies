import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

namespace Balance

open Finset
open scoped Classical
noncomputable section

abbrev Word (d : ℕ) := ℕ → Fin d

def num {d : ℕ} (w : Word d) (c : Fin d) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => num w c i n + if w (i+n) = c then 1 else 0

/-- Quantifying over both orders of the two starting positions gives absolute
difference at most one for every letter and every length. -/
def Balanced {d : ℕ} (w : Word d) : Prop :=
  ∀ c i j n, num w c i n ≤ num w c j n + 1

/-- The length p+r factor at i has period p. -/
def Match {d : ℕ} (w : Word d) (i p r : ℕ) : Prop :=
  ∀ j < r, w (i+j) = w (i+p+j)

def AtMost {d : ℕ} (w : Word d) (z : ℝ) : Prop :=
  ∀ i p r, 0 < p → Match w i p r → (p : ℝ) + r ≤ z * p

/-- The infimum over words of their critical exponents is attained.
For an individual word, the upper cut is empty in the unbounded case. -/
def Conjecture : Prop := ∀ d : ℕ, 11 ≤ d →
  IsLeast {z : ℝ | ∃ w : Word d, Balanced w ∧ AtMost w z}
    (((d : ℝ)-1)/(d-2))

def Upper (d : ℕ) : Prop :=
  ∃ w : Word d, Balanced w ∧ ∀ i p r, 0 < p → Match w i p r → (d-2)*r ≤ p

def Lower (d : ℕ) : Prop :=
  ∀ w : Word d, Balanced w → ∃ i p r, 0 < p ∧ Match w i p r ∧ p ≤ (d-2)*r

end
end Balance
