import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A closure operator and its ordered implications -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α]

def ClosedMap (C : Finset α → Finset α) : Prop :=
  (∀ s, s ⊆ C s) ∧ (∀ s t, s ⊆ t → C s ⊆ C t) ∧ (∀ s, C (C s) = C s)

def pv (E : Finset (Finset α)) (s : Finset α) : Finset α :=
  s.filter fun i => s.erase i ∉ E

def toll (k : ℕ) : ℝ := k + if k = 0 then 0 else 1

variable [Fintype α]

def rows (C : Finset α → Finset α) : Finset (Finset α) :=
  univ.filter fun s => C s = s

def before (s x : Finset α) (j : α) : Finset α :=
  (s.filter fun i => i < j) ∪ (x.filter fun i => j < i)

def marks (C : Finset α → Finset α) (s x : Finset α) : Finset α :=
  univ.filter fun j => j ∈ C (before s x j)

def flags (C : Finset α → Finset α) (s : Finset α) : Finset α :=
  marks C s (C s)

def wt (C : Finset α → Finset α) (s : Finset α) : ℝ :=
  1 / 2^(flags C s).card

def mass (C : Finset α → Finset α) (a : Finset α → ℝ) (s : Finset α) : ℝ :=
  wt C s * a (C s)

def event (C : Finset α → Finset α) (j : α) : Finset (Finset α) :=
  ((univ.erase j).powerset).filter fun s => j ∈ C s

def bit (s : Finset α) (i : α) : ℝ := if i ∈ s then 1 else 0

end
end Trigger
