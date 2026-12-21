import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closure operators and forced points -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α]

def ClosedMap (C : Finset α → Finset α) : Prop :=
  (∀ s, s ⊆ C s) ∧ (∀ s t, s ⊆ t → C s ⊆ C t) ∧ (∀ s, C (C s) = C s)

def pv (E : Finset (Finset α)) (s : Finset α) : Finset α :=
  s.filter fun i => s.erase i ∉ E

variable [Fintype α]

def rows (C : Finset α → Finset α) : Finset (Finset α) :=
  univ.filter fun s => C s = s

def event (C : Finset α → Finset α) (j : α) : Finset (Finset α) :=
  ((univ.erase j).powerset).filter fun s => j ∈ C s

def bit (s : Finset α) (i : α) : ℝ := if i ∈ s then 1 else 0

end
end Trigger
