import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

def ballot (R : Type*) [CommRing R] : ℕ → ℕ → R
  | 0, j => if j = 0 then 1 else 0
  | _+1, 0 => 0
  | n+1, j+1 => if j ≤ n then (↑((2*n-j).choose n) : R) - ↑((2*n-j).choose (n+1)) else 0

theorem edge (n : ℕ) : ballot R n n = 1 := by
  cases n with
  | zero => simp [ballot]
  | succ n => simp [ballot, show 2*n-n=n by omega]

theorem outside {n j : ℕ} (h : n < j) : ballot R n j = 0 := by
  cases n with
  | zero => simp [ballot, Nat.ne_of_gt h]
  | succ n =>
    cases j with
    | zero => omega
    | succ j =>
      simp [ballot,show ¬j ≤ n by omega]

theorem step (n j : ℕ) : ballot R (n+1) (j+1) - ballot R (n+1) (j+2) = ballot R n j := by
  rcases lt_trichotomy j n with h|h|h
  · cases n with
    | zero => omega
    | succ n =>
      have e : 2*(n+1)-j = 2*(n+1)-(j+1)+1 := by omega
      cases j with
      | zero =>
        simp only [ballot,ite_eq_left (show 0 ≤ n+1 by omega), ite_eq_left (show 0+1 ≤ n+1 by omega)]
        rw [show 2*(n+1)-0=2*(n+1)-1+1 by omega, Nat.choose_succ_succ,Nat.choose_succ_succ,
          show 2*(n+1)-1 = 2*n+1 by omega]
        rw [Nat.choose_symm (show n ≤ 2*n+1 by omega) |>.symm]
        simp [show 2*n+1-n=n+1 by omega]
      | succ j =>
        simp only [ballot, ite_eq_left (show j+1 ≤ n+1 by omega),ite_eq_left (show j+1+1 ≤ n+1 by omega),ite_eq_left (show j ≤ n by omega)]
        rw [e, Nat.choose_succ_succ,Nat.choose_succ_succ,
          show 2*(n+1)-(j+1+1)=2*n-j by omega]
        push_cast
        ring
  · subst j
    rw [edge, outside (by omega),edge,sub_zero]
  · rw [outside (by omega),outside (by omega),outside h,sub_zero]

def transform (f : ℕ → R) (n : ℕ) := ∑ j ∈ range (n+1), ballot R n j * f j

def pref (f : ℕ → R) (j : ℕ) := ∑ s ∈ range (j+1), f (s+1)

theorem by_parts (b f : ℕ → R) (n : ℕ) :
    (∑ s ∈ range (n+1), (b s - b (s+1)) * pref f s) =
    (∑ s ∈ range (n+1), b s * f (s+1)) - b (n+1) * pref f n := by
  induction n with
  | zero => simp [pref, sub_mul]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun s => b s * f (s+1)) (n+1),
      show pref f (n+1) = pref f n + f (n+2) by exact sum_range_succ _ _]
    ring

theorem produce (f : ℕ → R) (n : ℕ) : transform f (n+1) = transform (pref f) n := by
  unfold transform
  simp_rw [← step n]
  rw [by_parts (fun j => ballot R (n+1) (j+1)), sum_range_succ']
  simp [ballot]

end CatalanHankel
