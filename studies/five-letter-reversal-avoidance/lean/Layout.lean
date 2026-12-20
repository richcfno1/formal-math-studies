import Source

namespace Reversal

/-- A block consists of b short pieces, then c long pieces. -/
structure Layout where
  b : ℕ
  c : ℕ
  hc : c ≤ 2
  size : 6 ≤ 3*b + 4*c

def width (L : Layout) := 3*L.b + 4*L.c

theorem wide (L : Layout) : 6 ≤ width L := L.size
theorem pos (L : Layout) : 0 < width L := Nat.lt_of_lt_of_le (by decide) (wide L)

/-- Slot 0 or 1 is a marker, slot 2 a colour, slot 3 its cyclic successor. -/
def slot (L : Layout) (t : ℕ) :=
  if t < 3*L.b then t % 3 else (t - 3*L.b) % 4

def emit (a : Fin 3) (r : ℕ) : Fin 5 :=
  if _hr : r < 2 then ⟨r,by omega⟩
  else if r = 2 then ⟨a.val+2,by omega⟩ else ⟨(a.val+1)%3+2,by omega⟩

def code (L : Layout) (u : ℕ → Fin 3) (i : ℕ) : Fin 5 :=
  emit (u (i / width L)) (slot L (i % width L))

theorem at_block (L : Layout) (u : ℕ → Fin 3) (a : ℕ) {t : ℕ} (ht : t < width L) :
    code L u (t + width L*a) = emit (u a) (slot L t) := by
  rw [code,Nat.add_mul_div_left _ _ (pos L),Nat.div_eq_of_lt ht,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

def Adj (r s : ℕ) : Prop :=
  (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 2) ∨ (r = 2 ∧ (s = 3 ∨ s = 0)) ∨ (r = 3 ∧ s = 0)

theorem slot_first (L : Layout) : slot L 0 = 0 := by
  unfold slot
  split <;> omega

theorem slot_end (L : Layout) :
    slot L (width L - 1) = 2 ∨ slot L (width L - 1) = 3 := by
  have := L.size
  unfold slot width
  split
  · left
    rw [show 3*L.b+4*L.c-1 = 2+3*(L.b-1) by omega,Nat.add_mul_mod_self_left]
  right
  rw [show 3*L.b+4*L.c-1-3*L.b = 3+4*(L.c-1) by omega,Nat.add_mul_mod_self_left]

theorem slot_last (L : Layout) : 2 ≤ slot L (width L - 1) := by
  have := slot_end L
  omega

theorem slot_adj (L : Layout) (t : ℕ) :
    Adj (slot L t) (slot L (t+1)) := by
  unfold slot Adj
  split <;> split <;> omega

theorem slot_wrap (L : Layout) : Adj (slot L (width L-1)) (slot L 0) := by
  have := slot_end L
  rw [slot_first]
  unfold Adj
  omega

theorem circle (L : Layout) (i : ℕ) :
    Adj (slot L (i % width L)) (slot L ((i+1) % width L)) := by
  have lt := Nat.mod_lt i (pos L)
  rw [← Nat.mod_add_mod i (width L) 1]
  by_cases h : i % width L + 1 < width L
  · rw [Nat.mod_eq_of_lt h]
    exact slot_adj L _
  rw [show i % width L + 1 = width L by omega,Nat.mod_self,
      show i % width L = width L - 1 by omega]
  exact slot_wrap L

theorem cut_equal (L : Layout) {a r : ℕ} (ha : 0 < a) (hr : 0 < r) (e : a+r = width L)
    (sa : slot L a = 0) (sr : slot L r = 0) :
    slot L (a-1) = slot L (width L - 1) := by
  have := L.hc
  unfold width at *
  unfold slot at *
  split at sa <;> split at sr <;> split <;> split <;> omega

end Reversal
