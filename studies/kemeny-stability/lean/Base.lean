import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent choices of one successor at every vertex. -/
namespace Kemeny
open Finset
open scoped Classical
variable {V : Type} [Fintype V]

def Law (P : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

noncomputable def wt (P : V → V → ℝ) (f : V → V) : ℝ := ∏ i, P i (f i)

/-- Every nonempty forward-invariant set meets the target set. -/
def Hits (f : V → V) (S : Finset V) : Prop :=
  ∀ T : Finset V, T.Nonempty → (∀ i ∈ T, f i ∈ T) → ∃ r ∈ T, r ∈ S

noncomputable def roots (f : V → V) : Finset V :=
  univ.filter fun i => Hits f {i}

def Tour (f : V → V) : Prop := roots f = univ

theorem mem_roots {f : V → V} {i : V} : i ∈ roots f ↔ Hits f {i} := by
  simp [roots]

end Kemeny
