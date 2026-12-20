import Intermediate.IGridSeamMask

namespace IGrid.SeamMini
open Local

def prevOn (A u : Nat) := decide (u ≠ 6 ∧ (u ≠ 8 ∨ A < 64))

def early (m A x : Nat) :=
  unspin m (if prevOn A (x/6) then unspin m x else x)

def figure (A h : Nat) (f : Nat → Nat) (b : Nat) :=
  let H := 2*h
  let odd := paint (fun i => decide ((A-1-i)%2=1)) A
  let even := low A ^^^ odd
  let base := paint (fun i => (f (min A (H-1-i))).testBit b) H
  rows A H 0 odd even base h

def charts (A b : Nat) : Nat × Nat :=
  let h := (A+1)/2+1
  let B := A*h
  let m := (A-2)/6
  let x := figure A h (early m A) b
  let y := figure A h (unspin m) b
  let z := figure A h (seamPerm m A) b
  let w := figure A h (fun v => seamPerm m A (spin m v)) b
  let top := paint (fun i => (A-1-i).testBit b) A
  (x ||| (y <<< B) ||| (top <<< (2*B)),(z ||| (w <<< B)) <<< (2*B+1))

def check (A : Nat) : Bool :=
  let B := A*((A+1)/2+1)
  let ps := (List.range 8).map (charts A)
  let m := (A-2)/6
  (List.range (46*A)).all fun p =>
    p==0 || (
    let d := p/A
    let b := diff p ps
    let c := b ||| (b >>> (min 1 d))
    let s := c ||| (c >>> (min 2 (d-1)))
    let t := s ||| (s >>> (min 1 (d-3)))
    let a := 2*B+A-p-d
    let w := low (2*B+1+seamLen m A-a)
    (((t >>> a) &&& w) == w))

end IGrid.SeamMini
