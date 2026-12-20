import Limit.Cap

/-!
A short-period certificate is a list of projections onto a two-letter alphabet.
One bit of a natural number represents one position. The checks below compare
all starting positions simultaneously.
-/
namespace Uniform
open LimitWords

structure Plane where
  visible : Nat
  hidden : Nat

def low (r : Nat) := (1 <<< r : Nat) - 1

/-- In the shift register, a one swaps the old head and the hidden entry. -/
def Plane.valid (z : Plane) (a bits len : Nat) : Bool :=
  let crossed := (z.visible ^^^ z.hidden) &&& bits
  let bad := ((z.visible >>> a) ^^^ z.visible ^^^ crossed) |||
             ((z.hidden >>> 1) ^^^ z.hidden ^^^ crossed)
  bad &&& low len == 0

def diff (p : Nat) : List Plane → Nat
  | [] => 0
  | z :: rest => (z.visible ^^^ (z.visible >>> p)) ||| diff p rest

/-- At bit i, detect a mismatch at one of i through i+k. Insufficient
fuel could only produce a false negative, never a false positive. -/
def spread (d k : Nat) : Nat → Nat
  | 0 => d
  | f+1 =>
    if k = 0 then d else
      let b := spread d (k/2) f
      b ||| (b >>> (k-k/2))

def covers (ps : List Plane) (a starts p : Nat) : Bool :=
  (spread (diff p ps) (cap a p) 9 &&& low starts) == low starts

def sample (ps : List Plane) (a bits len starts stop : Nat) : Bool :=
  decide (starts + stop + stop/a ≤ len) &&
  (ps.all fun z => z.valid a bits len) &&
  (List.range stop).all (fun p => p == 0 || covers ps a starts p)

end Uniform
