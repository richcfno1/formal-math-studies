import Mask

namespace Pyramid
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

def idx (d : ℕ) (rev : Bool) (j : ℕ) := if rev then d-j-2 else j

def Trace (d : ℕ) (rev : Bool) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | j+1, x, y =>
    let i := idx d rev j
    Peak x i ∧ (cut x i = y ∨ Trace d rev j (cut x i) y)

def reaches (d x y : ℕ) : Prop :=
  ∃ (rev : Bool) (m : ℕ), m ≤ d-1 ∧ Trace d rev m x y

variable {d t x y m : ℕ} {rev : Bool}

theorem sweep_first (hm : m ≤ d-1) (hx : x < 2^d) :
    (loop d t rev m).1.testBit x ↔ ∃ y, Trace d rev m x y ∧ t.testBit y := by
  induction m generalizing x with
  | zero => simp [loop,Trace]
  | succ m ih =>
    have h : idx d rev m + 2 ≤ d := by unfold idx; split <;> omega
    have e : cut x (idx d rev m) < 2^d :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx
    rw [loop]
    change (shift d (idx d rev m) (t ||| (loop d t rev m).1)).testBit x ↔ _
    rw [shift_iff _ h hx, Nat.testBit_or, Bool.or_eq_true, ih (by omega) e]
    constructor
    · rintro ⟨hp,a|⟨y,hy,ht⟩⟩
      · exact ⟨_,by rw [Trace]; exact ⟨hp,Or.inl rfl⟩,a⟩
      · exact ⟨y,by rw [Trace]; exact ⟨hp,Or.inr hy⟩,ht⟩
    · rintro ⟨y,hy,ht⟩
      rw [Trace] at hy
      obtain ⟨hp, rfl|h'⟩ := hy
      · exact ⟨hp,Or.inl ht⟩
      · exact ⟨hp,Or.inr ⟨_,h',ht⟩⟩

theorem sweep_second (hm : m ≤ d-1) (hx : x < 2^d) :
    (loop d t rev m).2.testBit x ↔ ∃ i ≤ m, ∃ y, Trace d rev i x y ∧ t.testBit y := by
  induction m with
  | zero => simp [loop,Trace]
  | succ m ih =>
    have b : (loop d t rev (m+1)).2 =
        (loop d t rev m).2 ||| (loop d t rev (m+1)).1 := by rw [loop]
    rw [b, Nat.testBit_or, Bool.or_eq_true, ih (by omega), sweep_first hm hx]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨m+1,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = m+1
      · subst i; exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

theorem pre_iff (hx : x < 2^d) :
    (pre d t).testBit x ↔ ∃ y, reaches d x y ∧ t.testBit y := by
  rw [pre,Nat.testBit_or,Bool.or_eq_true,sweep_second (le_refl _) hx,
    sweep_second (le_refl _) hx]
  constructor
  · rintro (⟨i,hi,y,h,ht⟩|⟨i,hi,y,h,ht⟩)
    · exact ⟨y,⟨true,i,hi,h⟩,ht⟩
    · exact ⟨y,⟨false,i,hi,h⟩,ht⟩
  · rintro ⟨y,⟨rev,m,hm,h⟩,ht⟩
    cases rev
    · exact Or.inr ⟨m,hm,y,h,ht⟩
    · exact Or.inl ⟨m,hm,y,h,ht⟩

theorem trace_lt (h : Trace d rev m x y) : y < x := by
  induction m generalizing x with
  | zero => simp [Trace] at h
  | succ m ih =>
    rw [Trace] at h
    obtain ⟨hp,h'⟩ := h
    have h1 := peak_size hp
    have h2 := Nat.two_pow_pos (idx d rev m)
    rw [Nat.pow_succ] at h1
    have e : cut x (idx d rev m) < x := by unfold cut; omega
    rcases h' with rfl|h'
    · exact e
    · exact lt_trans (ih h') e

end
end Pyramid
