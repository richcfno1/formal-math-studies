import Circular.GridSlots

/-!
The batch transition and the exceptional permutation, in physical
slot coordinates. The additional slot 2h−2 is represented by A.
-/
namespace IGrid

def slot (A h u x : Nat) := min A (Grid.slot h u x)

def spin (m x : Nat) : Nat :=
  if x < 6*m then
    if x%6 = 2 then x+1 else if x%6 = 3 then x+2 else
    if x%6 = 5 then x-1 else if x%6 = 4 then x-2 else x
  else x

def unspin (m x : Nat) : Nat :=
  if x < 6*m then
    if x%6 = 3 then x-1 else if x%6 = 5 then x-2 else
    if x%6 = 4 then x+1 else if x%6 = 2 then x+2 else x
  else x

def seamLen (m A : Nat) := if A-6*m ≤ 3 then 0 else 4+(A+1)%2

def seamPerm (m A x : Nat) : Nat :=
  let l := A+(A+1)%2
  let r := seamLen m A
  let s := A-r
  if x=0 then l-1 else
  if l ≤ x then x else
  if 0 < r ∧ s ≤ x ∧ x < s+4 then
    if x=s then s+1 else if x=s+1 then s-1 else if x=s+2 then s+2 else s
  else x-1

theorem unspin_spin (m x : Nat) : unspin m (spin m x) = x := by
  unfold spin unspin
  repeat' first | omega | split

theorem spin_unspin (m x : Nat) : spin m (unspin m x) = x := by
  unfold unspin spin
  repeat' first | omega | split

theorem spin_inj (m : Nat) {x y : Nat} (eq : spin m x = spin m y) : x=y := by
  rw [← unspin_spin m x, eq, unspin_spin]

theorem spin_group (m x : Nat) : spin m x / 6 = x/6 := by
  unfold spin
  repeat' first | omega | split

theorem spin_bound {m A h x : Nat} (sh : Grid.Shape m A h) (hx : x ≤ A) :
    spin m x ≤ A := by
  have := sh.low
  unfold spin
  repeat' first | omega | split

theorem seamLen_le (m A : Nat) : seamLen m A ≤ 5 := by
  unfold seamLen; split <;> omega

theorem seamPerm_mid (m A x : Nat) (lo : 0 < x) (hi : x+seamLen m A < A) :
    seamPerm m A x = x-1 := by
  unfold seamPerm
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem seamPerm_bound {m A : Nat} (x : Nat) (hx : x ≤ A) :
    seamPerm m A x ≤ A := by
  unfold seamPerm
  simp only
  unfold seamLen
  repeat' first | omega | split

set_option maxHeartbeats 2000000 in
theorem seamPerm_inj {m A h : Nat} (sh : Grid.Shape m A h) {x y : Nat}
    (eq : seamPerm m A x = seamPerm m A y) : x = y := by
  have := sh.min
  have := sh.low
  unfold seamPerm at eq
  simp only at eq
  unfold seamLen at eq
  repeat' first | omega | split at eq

end IGrid
