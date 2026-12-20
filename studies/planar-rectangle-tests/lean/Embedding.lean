import Layouts

/-! # Two induced subgraphs of the fifth power of the seven-edge graph

A word is a pair of five-bit masks. The first mask marks the positions
occupied by 0, the second marks those occupied by 1, and the remaining
positions carry the wildcard. In a binary literal the leftmost digit
corresponds to the first symbol of the displayed word.
-/

namespace RectTest

def legalWord (u : ℕ × ℕ) : Prop :=
  u.1 < 2^5 ∧ u.2 < 2^5 ∧ u.1 &&& u.2 = 0

/-- Two opposite fixed letters in the same position forbid an edge. -/
def fifthEdge (u v : ℕ × ℕ) : Prop :=
  u.1 &&& v.2 = 0 ∧ u.2 &&& v.1 = 0

theorem disjoint_positions {a b : ℕ} (ha : a < 2^5) :
    a &&& b = 0 ↔ ∀ j : Fin 5, a.testBit j = false ∨ b.testBit j = false := by
  constructor
  · intro h j
    rw [← Bool.and_eq_false_iff, ← Nat.testBit_and, h, Nat.zero_testBit]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases hj : j < 5
    · exact h ⟨j, hj⟩
    · exact Or.inl (Nat.testBit_lt_two_pow
        (ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))))

/-- The mask test is exactly the five coordinate tests. -/
theorem fifthEdge_iff {u v : ℕ × ℕ} (hu : legalWord u) :
    fifthEdge u v ↔ ∀ j : Fin 5,
      (u.1.testBit j = false ∨ v.2.testBit j = false) ∧
      (u.2.testBit j = false ∨ v.1.testBit j = false) := by
  rw [fifthEdge, disjoint_positions hu.1, disjoint_positions hu.2.1]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-- Each entry carries a block number and a word. Distinctness concerns
the words themselves, independently of their block numbers. -/
def fitsSide (L : List (ℕ × ℕ)) (side : ℕ × ℕ → ℕ) (ws : List (ℕ × ℕ × ℕ)) : Prop :=
  ws.length = 21 ∧ (ws.map Prod.snd).Nodup ∧
  (∀ u ∈ ws, u.1 < L.length ∧ legalWord u.2) ∧
  (∀ k : Fin L.length, (ws.map Prod.fst).count k.val = 2 ^ side (L.get k))

/-- The two lists give an induced embedding of the disjoint rectangles. -/
def inducedFifth (L : List (ℕ × ℕ)) (xs ys : List (ℕ × ℕ × ℕ)) : Prop :=
  fitsSide L Prod.fst xs ∧ fitsSide L Prod.snd ys ∧
  (∀ u ∈ xs, ∀ v ∈ ys, fifthEdge u.2 v.2 ↔ u.1 = v.1)

def xLeft : List (ℕ × ℕ × ℕ) :=
  [(0, 0b11111, 0b00000), (0, 0b11110, 0b00000), (0, 0b11101, 0b00000),
   (0, 0b11100, 0b00000), (1, 0b11011, 0b00100), (1, 0b11010, 0b00100),
   (2, 0b11001, 0b00110), (2, 0b11000, 0b00110), (3, 0b10111, 0b01000),
   (3, 0b10110, 0b01000), (4, 0b10101, 0b01010), (4, 0b10100, 0b01010),
   (5, 0b10011, 0b01100), (5, 0b10010, 0b01100), (6, 0b10001, 0b01110),
   (6, 0b10000, 0b01110), (7, 0b01110, 0b10000), (8, 0b01100, 0b10010),
   (9, 0b01010, 0b10100), (10, 0b01000, 0b10110), (11, 0b00111, 0b11000)]

def xRight : List (ℕ × ℕ × ℕ) :=
  [(0, 0b11111, 0b00000), (0, 0b11110, 0b00000), (0, 0b11101, 0b00000),
   (0, 0b11100, 0b00000), (1, 0b11011, 0b00100), (1, 0b11010, 0b00100),
   (2, 0b11001, 0b00110), (2, 0b11000, 0b00110), (3, 0b10110, 0b01000),
   (4, 0b10100, 0b01010), (5, 0b10010, 0b01100), (6, 0b10000, 0b01110),
   (7, 0b01111, 0b10000), (7, 0b01110, 0b10000), (8, 0b01101, 0b10010),
   (8, 0b01100, 0b10010), (9, 0b01011, 0b10100), (9, 0b01010, 0b10100),
   (10, 0b01001, 0b10110), (10, 0b01000, 0b10110), (11, 0b00111, 0b11000)]

def yLeft : List (ℕ × ℕ × ℕ) :=
  [(0, 0b11111, 0b00000), (0, 0b11110, 0b00000), (0, 0b11101, 0b00000),
   (0, 0b11100, 0b00000), (1, 0b11011, 0b00100), (1, 0b11010, 0b00100),
   (1, 0b11001, 0b00100), (1, 0b11000, 0b00100), (2, 0b10110, 0b01000),
   (2, 0b10100, 0b01000), (3, 0b10010, 0b01100), (3, 0b10000, 0b01100),
   (4, 0b01111, 0b10000), (5, 0b01110, 0b10001), (6, 0b01101, 0b10010),
   (7, 0b01100, 0b10011), (8, 0b01011, 0b10100), (9, 0b01010, 0b10101),
   (10, 0b01001, 0b10110), (11, 0b01000, 0b10111), (12, 0b00111, 0b11000)]

def yRight : List (ℕ × ℕ × ℕ) :=
  [(0, 0b11110, 0b00000), (0, 0b11100, 0b00000), (1, 0b11010, 0b00100),
   (1, 0b11000, 0b00100), (2, 0b10111, 0b01000), (2, 0b10110, 0b01000),
   (2, 0b10101, 0b01000), (2, 0b10100, 0b01000), (3, 0b10011, 0b01100),
   (3, 0b10010, 0b01100), (3, 0b10001, 0b01100), (3, 0b10000, 0b01100),
   (4, 0b01111, 0b10000), (5, 0b01110, 0b10001), (6, 0b01101, 0b10010),
   (7, 0b01100, 0b10011), (8, 0b01011, 0b10100), (9, 0b01010, 0b10101),
   (10, 0b01001, 0b10110), (11, 0b01000, 0b10111), (12, 0b00111, 0b11000)]

theorem induced_X : inducedFifth X xLeft xRight := by
  unfold inducedFifth fitsSide legalWord fifthEdge
  decide +kernel

theorem induced_Y : inducedFifth Y yLeft yRight := by
  unfold inducedFifth fitsSide legalWord fifthEdge
  decide +kernel

end RectTest
