import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ExtendedBell
open Finset


open PowerSeries
abbrev Params := Multiset ℕ

/-- A parameter k is stored as k-1. -/
def Q (K : Params) (n : ℕ) := (K.map (fun i => (i+1).ascFactorial n)).prod
def den (K : Params) (n : ℕ) := n.factorial * Q K n
def hyper (K : Params) : PowerSeries ℚ := mk (fun n => 1/(den K n:ℚ))
def bellSeries (K : Params) : PowerSeries ℚ := (exp ℚ).subst (hyper K - 1)
def B (K : Params) (n : ℕ) : ℚ := den K n * coeff n (bellSeries K)

variable {K L : Params} {a b i j n : ℕ}

theorem Q_cons (a : ℕ) (K : Params) (n : ℕ) :
    Q (a ::ₘ K) n = (a+1).ascFactorial n * Q K n := by simp [Q]

theorem Q_empty (n : ℕ) : Q 0 n = 1 := by simp [Q]

theorem Q_add (K L : Params) (n : ℕ) : Q (K+L) n = Q K n * Q L n := by simp [Q]

theorem Q_zero (K : Params) : Q K 0 = 1 := by simp [Q]

theorem Q_pos (K : Params) (n : ℕ) : 0 < Q K n := by
  induction K using Multiset.induction_on with
  | empty => rw [Q_empty]; decide
  | cons i K ih => rw [Q_cons]; exact Nat.mul_pos (Nat.ascFactorial_pos _ _) ih

theorem den_pos (K : Params) (n : ℕ) : 0 < den K n :=
  Nat.mul_pos (Nat.factorial_pos _) (Q_pos _ _)

theorem start (K : Params) : MvPowerSeries.constantCoeff (hyper K - 1) = 0 := by
  change constantCoeff (hyper K - 1) = 0
  simp [hyper,den,Q_zero]

theorem initial (K : Params) : B K 0 = 1 := by
  rw [B,coeff_zero_eq_constantCoeff]
  have h := constantCoeff_subst_of_constantCoeff_zero (start K) (exp ℚ)
  change constantCoeff (bellSeries K) = _ at h
  simp [h,den,Q_zero]

theorem differential (K : Params) :
    derivative (bellSeries K) = bellSeries K * derivative (hyper K) := by
  rw [bellSeries,derivative_subst (HasSubst.of_constantCoeff_zero (start K)),derivative_exp,
    map_sub,derivative_one,sub_zero]

theorem coeff_rule (K : Params) (n : ℕ) :
    coeff (n+1) (bellSeries K) * (n+1:ℚ) =
    ∑ j ∈ range (n+1), coeff j (bellSeries K) *
      (1/(den K (n-j+1):ℚ) * ((↑(n-j):ℚ)+1)) := by
  rw [← coeff_derivative,differential,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (bellSeries K) * coeff j (derivative (hyper K)))]
  exact sum_congr rfl (fun i _ => by rw [coeff_derivative,hyper,coeff_mk])

def ker (K : Params) (x y : ℕ) : ℚ := Q K (x+y) / ((Q K x:ℚ) * Q K y)

theorem ker_pos (K : Params) (x y : ℕ) : 0 < ker K x y := by
  have := Q_pos K x
  have := Q_pos K y
  have := Q_pos K (x+y)
  unfold ker
  positivity

theorem term (K : Params) (u : j ≤ n) :
    (n.factorial:ℚ) * Q K (n+1) * (coeff j (bellSeries K) *
      (1/(den K (n-j+1):ℚ) * ((↑(n-j):ℚ)+1))) =
    (n.choose j:ℚ) * ker K j (n-j+1) * B K j := by
  have q : (n.choose j:ℚ)*j.factorial*(n-j).factorial = (n.factorial:ℚ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial u
  rw [B,ker,show j+(n-j+1)=n+1 by omega,den,den,Nat.factorial_succ]
  push_cast
  have := Q_pos K j
  have := Q_pos K (n-j+1)
  have := Nat.factorial_pos (n-j)
  field_simp
  rw [← q]
  ring

theorem recursion (K : Params) (n : ℕ) :
    B K (n+1) = ∑ j ∈ range (n+1), (n.choose j:ℚ) * ker K j (n-j+1) * B K j := by
  have a := congrArg (fun t : ℚ => (n.factorial:ℚ)*Q K (n+1)*t) (coeff_rule K n)
  rw [mul_sum] at a
  apply Eq.trans _ (a.trans (sum_congr rfl (fun j hj => term K (Nat.le_of_lt_succ (mem_range.mp hj)))))
  rw [B,den,Nat.factorial_succ]
  push_cast
  ring

end ExtendedBell
