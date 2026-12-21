import Layouts

/-!
# Intersection tables inside a power of two three-element chains

A mask records the positions where a row uses the second element of its
chain. The base row uses only the first element. In all formulas below
the two lists of labelled words omit the base row.
-/

namespace RectTest

def leftMask (x : ℕ) (i : Fin 27) : ℕ := if x.testBit i then 6 else 2
def rightMask (x : ℕ) (i : Fin 27) : ℕ := if x.testBit i then 5 else 1

/-- Coordinates on either chain meet by AND. Across chains only the
element of weight four can remain. -/
theorem meet_position (x y : ℕ) (i : Fin 27) :
    leftMask x i &&& leftMask y i = leftMask (x &&& y) i ∧
    rightMask x i &&& rightMask y i = rightMask (x &&& y) i ∧
    leftMask x i &&& rightMask y i = (if (x &&& y).testBit i then 4 else 0) := by
  simp only [leftMask, rightMask, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

/-- A bounded mask is determined by these 27 bits. -/
theorem mask_ext {x y : ℕ} (hx : x < 2^27) (hy : y < 2^27)
    (eq : ∀ i : Fin 27, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 27
  · exact eq ⟨i, hi⟩
  have h : (2:ℕ)^27 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (hx.trans_le h), Nat.testBit_lt_two_pow (hy.trans_le h)]

def wordsWithZero (A : List (ℕ × ℕ)) : List ℕ := 0 :: A.map Prod.snd

/-- Block labels and their multiplicities, together with meet closure. -/
def closedSide (L : List (ℕ × ℕ)) (side : ℕ × ℕ → ℕ) (A : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  A.length = 20 ∧ (wordsWithZero A).Nodup ∧
  (∀ x ∈ A, x.1 < L.length ∧ x.2 < 2^n) ∧
  (∀ k : Fin L.length, (A.map Prod.fst).count k.val = 2 ^ side (L.get k)) ∧
  (∀ x ∈ wordsWithZero A, ∀ y ∈ wordsWithZero A, x &&& y ∈ wordsWithZero A)

def rawOutputs (A B : List ℕ) : List ℕ :=
  (A.product B).map fun z => z.1 &&& z.2

/-- Counts of nonempty intersections for the 21 rows, sorted by row
order in the certificate. The initial zero is the base row. -/
def hitCounts (A B : List ℕ) : List ℕ :=
  A.map fun x => (B.filter fun y => x &&& y != 0).length

def hitProfile (ns : List ℕ) : Prop :=
  ns.count 0 = 1 ∧ ns.count 1 = 8 ∧ ns.count 2 = 8 ∧ ns.count 4 = 4

/-- The last singleton of the layout stands for the two base rows in
the edge basis. A nonempty raw output identifies its input pair. -/
def realizes (L : List (ℕ × ℕ)) (A B : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  L.getLast? = some (0,0) ∧ n ≤ 27 ∧
  closedSide L.dropLast Prod.fst A n ∧ closedSide L.dropLast Prod.snd B n ∧
  (∀ x ∈ A, ∀ y ∈ B, x.2 &&& y.2 ≠ 0 ↔ x.1 = y.1) ∧
  ((rawOutputs (wordsWithZero A) (wordsWithZero B)).filter (· != 0)).Nodup ∧
  ((rawOutputs (wordsWithZero A) (wordsWithZero B)).filter (· != 0)).length = 40 ∧
  (rawOutputs (wordsWithZero A) (wordsWithZero B)).count 0 = 401 ∧
  hitProfile (hitCounts (wordsWithZero A) (wordsWithZero B)) ∧
  hitProfile (hitCounts (wordsWithZero B) (wordsWithZero A))

def rawXLeft : List (ℕ × ℕ) :=
  [(0, 25), (0, 27), (0, 29), (0, 31),
   (1, 160), (1, 224), (2, 1280), (2, 1792),
   (3, 2048), (3, 6144), (4, 8192), (4, 24576),
   (5, 32768), (5, 98304), (6, 131072), (6, 393216),
   (7, 1572864), (8, 6291456), (9, 25165824), (10, 100663296)]

def rawXRight : List (ℕ × ℕ) :=
  [(0, 7), (0, 15), (0, 23), (0, 31),
   (1, 96), (1, 224), (2, 768), (2, 1792),
   (3, 6144), (4, 24576), (5, 98304), (6, 393216),
   (7, 524288), (7, 1572864), (8, 2097152), (8, 6291456),
   (9, 8388608), (9, 25165824), (10, 33554432), (10, 100663296)]

def rawYLeft : List (ℕ × ℕ) :=
  [(0, 9), (0, 11), (0, 13), (0, 15),
   (1, 144), (1, 176), (1, 208), (1, 240),
   (2, 3328), (2, 3840), (3, 53248), (3, 61440),
   (4, 65536), (5, 131072), (6, 262144), (7, 524288),
   (8, 1048576), (9, 2097152), (10, 4194304), (11, 8388608)]

def rawYRight : List (ℕ × ℕ) :=
  [(0, 7), (0, 15), (1, 112), (1, 240),
   (2, 768), (2, 1792), (2, 2816), (2, 3840),
   (3, 12288), (3, 28672), (3, 45056), (3, 61440),
   (4, 65536), (5, 131072), (6, 262144), (7, 524288),
   (8, 1048576), (9, 2097152), (10, 4194304), (11, 8388608)]

theorem raw_X : realizes X rawXLeft rawXRight 27 := by
  unfold realizes closedSide hitProfile
  decide +kernel

theorem raw_Y : realizes Y rawYLeft rawYRight 24 := by
  unfold realizes closedSide hitProfile
  decide +kernel

end RectTest
