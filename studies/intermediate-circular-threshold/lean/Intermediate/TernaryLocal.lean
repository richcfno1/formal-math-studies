import Intermediate.TernaryMask

namespace Ternary

/-- Concatenate a block with the remaining stream. -/
def join (b : Bool) (x : L) (u : Word) : Word := fun j =>
  if j < width b then glyph b x j else u (j-width b)

def two (a b : Bool) (x y : L) : Word := join a x (glyph b y)
def four (a b c d : Bool) (x y z t : L) : Word := join a x (join b y (two c d z t))

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- In any pair of adjacent, differently labelled blocks, an occurrence
of the first twelve letters of a block starts at a boundary. -/
theorem prefix_test :
    ∀ a b c : Bool, ∀ x y z : L, x ≠ y → ∀ i : Fin 23, i.val < width a →
      (∀ j : Fin 12, two a b x y (i.val+j.val) = glyph c z j.val) → i.val = 0 := by
  decide +kernel

/-- An occurrence of the last seven letters ends at a boundary. -/
theorem suffix_test :
    ∀ a b c : Bool, ∀ x y z : L, x ≠ y → ∀ i : Fin 23, i.val < width a →
      (∀ j : Fin 7, two a b x y (i.val+j.val) = glyph c z (width c - 7 + j.val)) →
      i.val+7 = width a := by
  decide +kernel

/-- Every short forbidden match would fit in four successive blocks.
The source forbids equal neighbours and squares of period two. -/
def mask (a b c d : Bool) (x y z t v : L) : Nat :=
  merge (width a) (ink a x v (width a))
    (merge (width b) (ink b y v (width b))
     (merge (width c) (ink c z v (width c)) (ink d t v (width d))))

theorem local_test :
    ∀ x y z t : L, x ≠ y → y ≠ z → z ≠ t → (x ≠ z ∨ y ≠ t) →
    ∀ a b c d : Bool, test (mask a b c d x y z t 0) (mask a b c d x y z t 1)
      (width a) 30 5 = true := by
  decide +kernel

theorem mask_bit (a b c d : Bool) (x y z t v : L) (j : Nat) (hj : j < 76) :
    (mask a b c d x y z t v).testBit j = decide (four a b c d x y z t j = v) := by
  have := widths a
  have := widths b
  have := widths c
  have := widths d
  simp only [four,join,two,mask,merge_bit]
  repeat' split
  all_goals first | omega | exact ink_bit _ _ _ _ _ (by omega)

variable {m z : Nat} {w : Word}

theorem adjacent (s : Size m z) (hw : Good m w) (x : Nat) : w x ≠ w (x+1) := by
  intro h
  apply hw.safe x 1 (by decide) (by have := s.big; omega)
  intro j hj
  rw [show j = 0 by omega]
  exact h

theorem spaced (s : Size m z) (hw : Good m w) (x : Nat) :
    w x ≠ w (x+2) ∨ w (x+1) ≠ w (x+3) := by
  by_cases h : w x = w (x+2)
  · right
    intro he
    apply hw.safe x 2 (by decide) (by have := s.big; omega)
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h
    · exact he
  · exact .inl h

theorem read_join (s : Size m z) {x r : Nat} (u : Word)
    (hu : ∀ j, j < r → image s w (edge m z (x+1)+j) = u j)
    (j : Nat) (hj : j < 19+r) :
    image s w (edge m z x+j) = join (flag m z x) (w x) u j := by
  have := widths (flag m z x)
  unfold join
  split
  · exact read _ _ _ _ (by assumption)
  · rw [← hu _ (by omega),step s,show edge m z x + width (flag m z x) +
       (j-width (flag m z x)) = edge m z x+j by omega]

theorem read_two (s : Size m z) (w : Word) (x : Nat) :
    ∀ j, j < 38 → image s w (edge m z x+j) =
      two (flag m z x) (flag m z (x+1)) (w x) (w (x+1)) j :=
  read_join (r:=19) s _ (fun j hj =>
    read _ _ _ _ (by have := widths (flag m z (x+1)); omega))

theorem read_four (s : Size m z) (w : Word) (x : Nat) :
    ∀ j, j < 76 → image s w (edge m z x+j) =
      four (flag m z x) (flag m z (x+1)) (flag m z (x+2)) (flag m z (x+3))
        (w x) (w (x+1)) (w (x+2)) (w (x+3)) j :=
  read_join (r:=57) s _ (read_join (r:=38) (x:=x+1) s _ (read_two s w (x+2)))

theorem short (s : Size m z) (hw : Good m w) (i p : Nat) (hp : 0 < p) (lt : p < 30) :
    ¬ Matches (image s w) i p (3*p/4+1) := by
  intro he
  obtain ⟨x,k,hk,hi⟩ := locate s i
  have := widths (flag m z x)
  have ok := local_test _ _ _ _ (adjacent s hw x) (adjacent s hw (x+1))
    (adjacent s hw (x+2)) (spaced s hw x)
    (flag m z x) (flag m z (x+1)) (flag m z (x+2)) (flag m z (x+3))
  apply impossible ok hk hp lt
  intro j hj
  have h := he j (by omega)
  rw [hi,show edge m z x+k+j = edge m z x+(k+j) by omega,
    show edge m z x+k+p+j = edge m z x+(k+p+j) by omega,
    read_four _ _ _ _ (by omega),read_four _ _ _ _ (by omega)] at h
  constructor <;> rw [mask_bit _ _ _ _ _ _ _ _ _ _ (by omega),
    mask_bit _ _ _ _ _ _ _ _ _ _ (by omega),h]

end Ternary
