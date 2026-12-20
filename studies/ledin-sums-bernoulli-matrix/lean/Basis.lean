import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def a (m r : ℕ) : ℚ :=
  if r=0 then 0 else (m+1).choose r * bernoulli' (m+1-r) / ((m:ℚ)+1)

def powers (m n : ℕ) : ℚ := ∑ k ∈ Ico 1 (n+1), (k:ℚ)^m

def P (m : ℕ) : ℚ[X] := ∑ r ∈ range (m+2), a m r • X^r

theorem evaluates (m n : ℕ) : (P m).eval (n:ℚ)=powers m n := by
  rw [P,eval_finsetSum,powers,sum_Ico_pow,Finset.sum_range_succ']
  simp only [eval_smul,eval_pow,eval_X,smul_eq_mul,show a m 0=0 by simp [a],zero_mul,add_zero]
  rw [←sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show m+1-1-i+1=m+1-i by omega,a,ite_eq_right (by omega),
    Nat.choose_symm (by omega : i≤m+1),show m+1-(m+1-i)=i by omega]
  ring

theorem eval_zero_P (m : ℕ) : (P m).eval 0=0 := by
  simpa [powers] using evaluates m 0

theorem eval_one_P (m : ℕ) : (P m).eval 1=1 := by
  simpa [powers] using evaluates m 1

theorem difference (m : ℕ) : P m - taylor (-1) (P m) = X^m := by
  apply Polynomial.eq_of_infinite_eval_eq
  have e : Function.Injective (fun n : ℕ => ((n+1:ℕ):ℚ)) := by
    intro i j u
    exact Nat.succ.inj (Nat.cast_injective (R:=ℚ) u)
  apply (Set.infinite_range_of_injective e).mono
  rintro _ ⟨n,rfl⟩
  change eval ((n+1:ℕ):ℚ) _=_
  rw [eval_sub,taylor_eval,show ((n+1:ℕ):ℚ)+ -1=n by push_cast;ring,
    evaluates,evaluates,powers,powers,sum_Ico_succ_top (by omega),eval_pow,eval_X]
  ring

def D : ℚ[X] →ₗ[ℚ] ℚ[X] := taylor 1 + LinearMap.id - taylor (-1)

theorem apply_D (p : ℚ[X]) : D p=taylor 1 p+p-taylor (-1) p := rfl

theorem action (m : ℕ) : D (P m) = taylor 1 (P m)+X^m := by
  rw [apply_D,add_sub_assoc,difference]

theorem leading (p : ℚ[X]) : (D p).coeff p.natDegree=p.leadingCoeff := by
  have t (x : ℚ) : (taylor x p).coeff p.natDegree=p.leadingCoeff := by
    rw [←leadingCoeff_taylor x p]
    simp only [leadingCoeff,natDegree_taylor]
  rw [apply_D,coeff_sub,coeff_add,t,t,add_sub_cancel_left]
  rfl

theorem injective : Function.Injective D := by
  apply (injective_iff_map_eq_zero D).mpr
  intro p h
  have t := leading p
  rw [h,coeff_zero] at t
  exact leadingCoeff_eq_zero.mp t.symm

end
end Ledin
