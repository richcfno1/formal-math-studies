import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Finite

/-! Cross-intersecting matchings, using literal finite sets of blocks
and classes. Distinctness across classes follows from the axioms. -/
namespace Cross
open Finset

abbrev Block (V : Type) := Finset V
abbrev Class (V : Type) := Finset (Block V)
abbrev Family (V : Type) := Finset (Class V)
variable {V : Type} {k : ℕ} {F : Family V}
variable {C D : Class V} {X Y : Block V}

def Valid (k : ℕ) (F : Family V) : Prop :=
  2 ≤ k ∧ 2 ≤ F.card ∧
  (∀ C ∈ F, 2 ≤ C.card) ∧
  (∀ C ∈ F, ∀ X ∈ C, X.card = k) ∧
  (∀ C ∈ F, ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Disjoint X Y) ∧
  (∀ C ∈ F, ∀ D ∈ F, C ≠ D → ∀ X ∈ C, ∀ Y ∈ D, ∃ x ∈ X, x ∈ Y)

def score (F : Family V) := ∑ C ∈ F, C.card * (C.card-1)

def Conjecture :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) (F : Family V),
    Valid k F → score F ≤ Nat.choose (2*k) k

theorem another {β : Type} {A : Finset β} (h : 2 ≤ A.card) (x : β) :
    ∃ y ∈ A, y ≠ x := by
  obtain ⟨a,i,b,j,n⟩ := one_lt_card.mp h
  by_cases p : a=x
  · exact ⟨b,j,p ▸ n.symm⟩
  · exact ⟨a,i,p⟩

namespace Valid
variable (h : Valid k F)
include h

theorem many (c : C ∈ F) : 2 ≤ C.card := h.2.2.1 C c
theorem uniform (c : C ∈ F) (x : X ∈ C) : X.card = k := h.2.2.2.1 C c X x

theorem apart (c : C ∈ F) (x : X ∈ C) (y : Y ∈ C) (n : X ≠ Y) :
    Disjoint X Y := h.2.2.2.2.1 C c X x Y y n

theorem meet (c : C ∈ F) (d : D ∈ F) (n : C ≠ D) (x : X ∈ C) (y : Y ∈ D) :
    ∃ z ∈ X, z ∈ Y := h.2.2.2.2.2 C c D d n X x Y y

theorem distinct (c : C ∈ F) (d : D ∈ F) (n : C ≠ D) : Disjoint C D := by
  apply disjoint_left.mpr
  intro X x x'
  obtain ⟨Y,y,p⟩ := another (h.many c) X
  obtain ⟨z,a,b⟩ := h.meet c d n y x'
  exact disjoint_left.mp (h.apart c y x p) a b

theorem small (c : C ∈ F) : C.card ≤ k := by
  obtain ⟨D,d,n⟩ := another h.2.1 C
  obtain ⟨X,x,_⟩ := another (h.many d) ∅
  have w : ∀ Y ∈ C, ∃ z ∈ Y, z ∈ X := fun _ y => h.meet c d n.symm y x
  have : Nonempty V := ⟨(card_pos.mp (show 0 < X.card by rw [h.uniform d x]; have := h.1; omega)).choose⟩
  choose! f p q using w
  rw [← h.uniform d x]
  apply card_le_card_of_injOn f (fun _ y => q _ y)
  intro Y y Z z e
  by_contra ne
  exact disjoint_left.mp (h.apart c y z ne) (p Y y) (e.symm ▸ p Z z)

theorem blocks [DecidableEq V] {R : Family V} (u : R ⊆ F) :
    (R.biUnion id).card = ∑ T ∈ R, T.card := by
  apply card_biUnion
  intro C c D d ne
  exact h.distinct (u c) (u d) ne

end Valid

theorem score_drop [DecidableEq V] (c : C ∈ F) : score (F.erase C) + C.card*(C.card-1) = score F :=
  sum_erase_add _ _ c

end Cross
