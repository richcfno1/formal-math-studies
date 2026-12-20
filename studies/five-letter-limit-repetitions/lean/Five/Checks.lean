import Limit.Uniform.MaskProof

namespace Five
open Uniform

/-- One natural number per binary digit of a letter. -/
structure Block where
  len : Nat
  a : Nat
  b : Nat
  c : Nat

def splice (n x y : Nat) := (x &&& low n) ||| (y <<< n)

def join (x y : Block) : Block :=
  ⟨x.len+y.len, splice x.len x.a y.a, splice x.len x.b y.b, splice x.len x.c y.c⟩

def Block.difference (u : Block) (p : Nat) :=
  (u.a ^^^ (u.a >>> p)) ||| (u.b ^^^ (u.b >>> p)) ||| (u.c ^^^ (u.c >>> p))

def last (p : Nat) := if p = 4 ∨ p = 40 then p/4 else (p-1)/4

def passes (u : Block) (n p : Nat) : Bool :=
  (spread (u.difference p) (last p) 15 &&& low n) == low n

def run (u : Block) (n s : Nat) : Nat → Bool
  | 0 => true
  | k+1 => passes u n (s+k) && run u n s k

def Range (x y : Block) (s t : Nat) : Prop :=
  ∀ p, s ≤ p → p < t → passes (join x y) x.len p = true

theorem oneRange (x y : Block) (s k : Nat)
    (ok : run (join x y) x.len s k = true) : Range x y s (s+k) := by
  induction k with
  | zero => intro p h h'; omega
  | succ k ih =>
    rw [run, Bool.and_eq_true] at ok
    intro p lo hi
    by_cases e : p = s+k
    · exact e.symm ▸ ok.1
    exact ih ok.2 p lo (by omega)

theorem merge {x y : Block} {s m t : Nat} (l : Range x y s m) (r : Range x y m t) :
    Range x y s t := by
  intro p lo hi
  by_cases h : p < m
  · exact l _ lo h
  exact r _ (by omega) hi

end Five
