import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite families and the integer sizes of their sections -/
namespace Rectangle
open Finset
variable {α : Type} [LinearOrder α]

def UC (G : Finset (Finset α)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, x ∪ y ∈ G

def Weak (G : Finset (Finset α)) : Prop :=
  G.Nonempty ∧ ∅ ∉ G ∧ UC G ∧ ∀ i : α, 2 * (G.filter fun x => i ∈ x).card ≤ G.card

def Least (G : Finset (Finset α)) : Prop :=
  Weak G ∧ ∀ H : Finset (Finset α), Weak H → G.card ≤ H.card

def support (G : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  (G.image fun g => g \ T).erase ∅

def count (G : Finset (Finset α)) (T x : Finset α) : ℕ :=
  (G.filter fun g => g \ T = x).card

def loss (w : Finset α → ℕ) (M N : ℕ) (Q : Finset (Finset α)) : ℤ :=
  (M:ℤ) + N * (Q.card:ℤ) - 2 * ((∑ x ∈ Q, w x : ℕ):ℤ)

def heavy (P : Finset (Finset α)) (w : Finset α → ℕ) (N : ℕ) :
    Finset (Finset α) := P.filter fun x => N < 2 * w x

structure Table (P : Finset (Finset α)) (w : Finset α → ℕ) (M N : ℕ) : Prop where
  cap : 2 ≤ N
  big : 4 ≤ M
  many : 2 ≤ P.card
  noempty : ∅ ∉ P
  closed : UC P
  sizes : ∀ x ∈ P, 0 < w x ∧ w x ≤ N
  merge : ∀ x ∈ P, ∀ y ∈ P, w x + w y ≤ w (x ∪ y) + N
  total : (∑ x ∈ P, w x) ≤ M
  gap : M < (∑ x ∈ P, w x) + N
  rare : ∀ i : α, 2 * (∑ x ∈ P with i ∈ x, w x) ≤ M
  small : ∀ Q ⊆ P, Q.Nonempty → Q.card < M → UC Q →
    ∃ i : α, Q.card < 2 * (Q.filter fun x => i ∈ x).card

end Rectangle
