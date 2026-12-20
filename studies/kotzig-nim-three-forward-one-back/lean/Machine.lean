import Tables

namespace Backward

/-- The missing option is coded as 3. A position has at most two legal moves. -/
def mex (a b : Nat) : Nat :=
  if a == 0 || b == 0 then
    if a == 1 || b == 1 then 2 else 1
  else 0

def edge (q : Nat) (x : Bool) : Nat :=
  (machine >>> (22*q + if x then 10 else 0)) &&& 1023

def label (q : Nat) : Nat := (machine >>> (22*q + 20)) &&& 3

def scan (q : Nat) : List Bool → Nat
  | [] => q
  | x :: xs => scan (edge q x) xs

def output (w : List Bool) : Nat := label (scan 0 w)

theorem read_append (q : Nat) (u v : List Bool) :
    scan q (u++v) = scan (scan q u) v := by
  induction u generalizing q <;> simp [scan, *]

def entry (t r j : Nat) := (t >>> (50*r + 10*j)) &&& 1023

def localTest (x y z e : Bool) (a b c : Nat) : Bool :=
  let k := label (edge a e)
  let f := if z then label (edge (edge (edge (edge c e) false) x) y) else 3
  let h := if e then label b else 3
  k == 3 || ((!z || decide (f<3)) && (!e || decide (h<3)) && k == mex f h)

def checkEdge (x y z e : Bool) (t n r : Nat) : Bool :=
  let a := entry t r 0
  let b := entry t r 1
  let c := entry t r 2
  let s := entry t r (if e then 4 else 3)
  decide (s<n) &&
    (entry t s 0 == edge a e) && (entry t s 1 == edge b e) &&
    (entry t s 2 == edge c e) && localTest x y z e a b c

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

def certificate (x y z : Bool) (t n : Nat) : Bool :=
  decide (0<n) && (entry t 0 0 == scan 0 [x,y,z]) &&
    (entry t 0 1 == scan 0 [false,x,y,z]) && (entry t 0 2 == 0) &&
    every (fun r => checkEdge x y z false t n r && checkEdge x y z true t n r) n

end Backward
