import Intermediate.TernaryMask

namespace Ternary
namespace Seeds

def decode (a b : Bool) : L := if a then 0 else if b then 1 else 2

def word (n x y : Nat) : Word := fun i => decode (x.testBit (i%n)) (y.testBit (i%n))

theorem unique : ∀ a b c d : Bool, (a && b) = false → (c && d) = false →
    decode a b = decode c d → a = c ∧ b = d := by decide

def accept (n x y : Nat) :=
  (x &&& y == 0) && test (merge n x x) (merge n y y) n (n/2+1) 9

theorem twice (n x i : Nat) (hi : i < 2*n) :
    (merge n x x).testBit i = x.testBit (i%n) := by
  rw [merge_bit]
  split
  · rw [Nat.mod_eq_of_lt (by omega : i<n)]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : i-n<n)]

theorem safe {n x y : Nat} (hn : 0 < n) (h : accept n x y = true) :
    Good n (word n x y) := by
  rw [accept,Bool.and_eq_true,beq_iff_eq] at h
  have disjoint (i : Nat) : (x.testBit i && y.testBit i) = false := by
    rw [← Nat.testBit_and,h.1,Nat.zero_testBit]
  apply good_of_half
  · intro i
    simp [word]
  intro i p hp half he
  have hi := Nat.mod_lt i hn
  apply impossible h.2 hi hp (by omega)
  intro j hj
  have eq := he j (by omega)
  unfold word at eq
  rw [twice _ _ _ (by omega),twice _ _ _ (by omega),
      twice _ _ _ (by omega),twice _ _ _ (by omega),
      Nat.mod_add_mod, Nat.add_assoc (i%n),Nat.mod_add_mod,←Nat.add_assoc]
  exact unique _ _ _ _ (disjoint _) (disjoint _) eq

def batch : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | n, (x,y)::rest => accept n x y && batch (n+1) rest

def Range (lo hi : Nat) : Prop := ∀ n, lo ≤ n → n < hi → ∃ w, Good n w

theorem batch_sound (n : Nat) (data : List (Nat × Nat)) (hn : 0 < n)
    (h : batch n data = true) : Range n (n+data.length) := by
  induction data generalizing n with
  | nil => intro i hi hi'; simp at hi'; omega
  | cons pair rest ih =>
    obtain ⟨x,y⟩ := pair
    rw [batch,Bool.and_eq_true] at h
    intro i lo hi
    by_cases e : n=i
    · subst i
      exact ⟨_,safe hn h.1⟩
    rw [List.length_cons] at hi
    exact ih (n+1) (by omega) h.2 i (by omega) (by omega)

theorem union {lo mid hi : Nat} (a : Range lo mid) (b : Range mid hi) : Range lo hi := by
  intro n hn hn'
  by_cases h : n < mid
  · exact a n hn h
  · exact b n (by omega) hn'

end Seeds
end Ternary
