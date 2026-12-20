import Five.Marker
import Limit.Definition

namespace Five
open LimitWords

/-- Literal conjunction for the two assertions on page 427.
The enumerating list is a finite set with no duplicate elements. -/
def Critical (u : Stream 5) (w : Word 5) : Prop :=
  (∃ i, seg u i w.length = w) ∧
    ∃ p, LeastPeriod w p ∧ 4*w.length = 5*p

def Counts (u : Stream 5) (n : Nat) : Prop :=
  ∃ ws : List (Word 5), ws.Nodup ∧ ws.length = n ∧ ∀ w, w ∈ ws ↔ Critical u w

def Conjecture47 : Prop :=
  (∃ u : Stream 5, Dejean u ∧ Counts u 45) ∧
  (∃ u : Stream 5, Dejean u ∧ Counts u 46 ∧ OnlyShortest u)

structure Code where
  H : Nat
  block : Source → Block
  ds : List Nat
  table : List (Word 5)

def shape (w : Word 5) : Prop :=
  0 < w.length ∧ 4*w.length = 5*(w.length*4/5) ∧
    w.take (w.length-w.length*4/5) = w.drop (w.length*4/5)

instance (w : Word 5) : Decidable (shape w) := by unfold shape; infer_instance

def Code.validPair (c : Code) (x y : Source) : Bool :=
  let a := c.block x
  let b := c.block y
  (join a b).valid && tableTest a b c.table 4 && tableTest a b c.table 40

def Code.testMarker (c : Code) (a x y : Source) : Bool :=
  markerTest c.H c.ds (c.block a) (c.block x) (c.block y) (a == x)

structure Checked (c : Code) : Prop where
  high : 4 ≤ c.H
  size : ∀ a, 12*c.H ≤ (c.block a).len ∧ (c.block a).len ≤ 13*c.H
  small : ∀ d ∈ c.ds, d < c.H
  proper : ∀ w ∈ c.table, shape w
  nodup : c.table.Nodup
  occurs : ∀ a, represented (c.block a) c.table = true
  pair : ∀ x y, x ≠ y → c.validPair x y = true
  safe : ∀ x y, x ≠ y → Range (c.block x) (c.block y) 1 (8*c.H)
  mark : ∀ x y, x ≠ y → ∀ a, c.testMarker a x y = true

theorem six (s : Source) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by revert s; decide

theorem casesSix {P : Source → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ a : Source, P a := by
  intro a
  rcases six a with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end Five
