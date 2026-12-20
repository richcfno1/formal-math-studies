import Digraphs

/-! Literal pieces, intersections, and unions from Sivaraman–Slilaty §5.1.
Here n counts the internal quadrilaterals, so their total is n+2. -/
namespace Squares

def four (i j : Fin 4) : Prop := i.val % 2 ≠ j.val % 2
def bic (i j : Fin 5) : Prop := decide (i.val < 2) ≠ decide (j.val < 2)

variable {V : Type} {k l : ℕ}

def HasEdge (p : Fin k → V) (R : Fin k → Fin k → Prop) (x y : V) :=
  ∃ i j, p i = x ∧ p j = y ∧ R i j

def Apart (p : Fin k → V) (q : Fin l → V) := ∀ i j, p i ≠ q j

def Joint (p : Fin k → V) (q : Fin l → V) :=
  ∃ i j, ∀ a b, p a = q b ↔ a = i ∧ b = j

def Seam (p : Fin 4 → V) (q : Fin 5 → V) :=
  ∃ i j a b, four i j ∧ bic a b ∧
    ∀ u v, p u = q v ↔ (u = i ∧ v = a) ∨ (u = j ∧ v = b)

structure Pieces (G : Graph) (n : ℕ) where
  left : Fin 5 → G.V
  right : Fin 5 → G.V
  q : Fin (n+2) → Fin 4 → G.V

def Graph.Bipartite (G : Graph) := ∃ c : G.V → Bool, ∀ x y, G.adj x y → c x ≠ c y

variable {G : Graph} {n : ℕ}

structure Described (p : Pieces G n) : Prop where
  left : Function.Injective p.left
  right : Function.Injective p.right
  square : ∀ i, Function.Injective (p.q i)
  disjoint : Apart p.left p.right
  next : ∀ i j, i.val + 1 = j.val → Joint (p.q i) (p.q j)
  distant : ∀ i j, i.val + 1 < j.val → Apart (p.q i) (p.q j)
  single : Joint (p.q 0) p.left
  edge : Seam (p.q (Fin.last (n+1))) p.right
  vertices : ∀ x, (∃ i, p.left i = x) ∨ (∃ i, p.right i = x) ∨ (∃ i j, p.q i j = x)
  edges : ∀ x y, G.adj x y ↔ HasEdge p.left bic x y ∨ HasEdge p.right bic x y ∨
    ∃ i, HasEdge (p.q i) four x y

structure Separated (p : Pieces G n) : Prop where
  first : ∀ i, i ≠ 0 → Apart (p.q i) p.left
  last : ∀ i, i ≠ Fin.last (n+1) → Apart (p.q i) p.right

def Conjecture :=
  ∀ (G : Graph) (n : ℕ) (p : Pieces G n), Described p → Forbidden G

def Restricted :=
  ∀ (G : Graph) (n : ℕ) (p : Pieces G n), Described p → Separated p → G.Bipartite → Forbidden G

end Squares
