import Intermediate.IGridClosureMap
import Intermediate.IGridSeam

/-! Powers of the two permutations at the end of special tiles. -/
namespace IGrid

def seamCycle (m A : Nat) :=
  A + (A+1)%2 - (if 0 < seamLen m A then 1 else 0)

def revertGroup (m t x : Nat) := if x/6=t then unspin m x else x

def rho (m A t x : Nat) := revertGroup m t (seamPerm m A x)

namespace Closure

variable {m A h t : Nat}

/-- The position of the top edit, or the first unused position if there is no edit. -/
def cut (m A : Nat) :=
  if 0 < seamLen m A then A-seamLen m A else A+(A+1)%2

theorem seam_base (m A : Nat) :
    seamPerm m A = base (A+(A+1)%2) (cut m A) := by
  funext x
  unfold seamPerm cut base
  simp only
  by_cases pos : 0 < seamLen m A
  · rw [ite_eq_left pos]
    repeat' first | omega | split
  · rw [ite_eq_right pos]
    repeat' first | omega | split

theorem cut_bounds (sh : Grid.Shape m A h) :
    6*m-3 ≤ cut m A ∧ cut m A ≤ A+(A+1)%2 := by
  have := sh.low
  have := seamLen_le m A
  unfold cut
  split <;> omega

theorem edit_space (ha : 240 ≤ A) (pos : 0 < seamLen m A) :
    cut m A + 4 ≤ A+(A+1)%2 := by
  rw [cut,ite_eq_left pos]
  unfold seamLen at *
  split at pos <;> split <;> omega

theorem reverse_rule (ht : t+1<m) (x : Nat) :
    revertGroup m t x =
      if x=6*t+2 then 6*t+4 else if x=6*t+3 then 6*t+2 else
      if x=6*t+4 then 6*t+5 else if x=6*t+5 then 6*t+3 else x := by
  unfold revertGroup unspin
  repeat' first | omega | split

theorem rho_splice (sh : Grid.Shape m A h) (ht : t+1<m) :
    rho m A t = splice (base (A+(A+1)%2) (cut m A)) (6*t+3) := by
  funext x
  have := cut_bounds sh
  have := sh.low
  let l := A+(A+1)%2
  let b := 6*t+3
  let s := cut m A
  rw [rho,seam_base,reverse_rule ht]
  by_cases near : b ≤ x ∧ x ≤ b+3
  · have e : base l s x = x-1 := by
      unfold base
      repeat' first | omega | split
    rw [show base (A+(A+1)%2) (cut m A) x = x-1 from e]
    unfold splice
    repeat' first | omega | split
  · have e : base l s x < 6*t+2 ∨ 6*t+5 < base l s x := by
      unfold base
      repeat' first | omega | split
    change base (A+(A+1)%2) (cut m A) x < 6*t+2 ∨
      6*t+5 < base (A+(A+1)%2) (cut m A) x at e
    unfold splice
    repeat' first | omega | split

end Closure

open Closure
variable {m A h t : Nat}

theorem seamCycle_ge (m : Nat) (ha : 240 ≤ A) : 2 ≤ seamCycle m A := by
  unfold seamCycle
  split <;> omega

theorem pi_closed (sh : Grid.Shape m A h) (ha : 240 ≤ A) (x : Nat) :
    repeatMap (seamPerm m A) (seamCycle m A) x = x := by
  have := cut_bounds sh
  have := sh.min
  rw [seam_base,seamCycle]
  by_cases pos : 0 < seamLen m A
  · rw [ite_eq_left pos]
    exact edited (by omega) (edit_space ha pos) x
  · rw [ite_eq_right pos,Nat.sub_zero,cut,ite_eq_right pos]
    exact plain _ x

theorem rho_closed (sh : Grid.Shape m A h) (ha : 240 ≤ A) (ht : t+1<m) (x : Nat) :
    repeatMap (rho m A t) (seamCycle m A-1) x = x := by
  have := cut_bounds sh
  have := sh.min
  rw [rho_splice sh ht]
  apply inserted (by omega) (by omega) (by omega)
  intro y
  rw [seamCycle]
  by_cases pos : 0 < seamLen m A
  · have := edit_space ha pos
    rw [ite_eq_left pos]
    exact edited (by omega) (by omega) _
  · rw [ite_eq_right pos,Nat.sub_zero,cut,ite_eq_right pos]
    exact plain _ y

end IGrid
