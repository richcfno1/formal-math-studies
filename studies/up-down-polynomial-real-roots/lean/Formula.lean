import Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace Up
open Polynomial Finset

theorem scale (r d : ℕ) :
    ((r+d+1).factorial : ℝ) = (r.factorial : ℝ) * height r d * (r+d).choose r := by
  have t : (r+d).choose r * r.factorial * d.factorial = (r+d).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial (show r ≤ r+d by omega)
  rw [Nat.factorial_succ, ← t, height]
  push_cast
  ring

theorem family (r d : ℕ) : IsUp (index r d) (poly r d) := by
  intro n hn hk
  have h : r+d+1 < n := by
    by_contra! u
    exact not_le_of_gt hk ((Nat.pow_le_pow_right (by decide) (by omega)).trans (size r d).1)
  have t := count_index h
  have c := congrArg (Nat.cast : ℕ → ℝ) t
  push_cast at c
  rw [poly,core,mul_assoc,mul_sub,eval_mul,eval_C,eval_sub,product_eval h,scale,eval_mul,
    eval_C,strip_eval (by omega),eq_sub_of_add_eq c]
  have g := height_pos r d
  have f : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

def value (r d : ℕ) (x : ℝ) : ℝ :=
  x * ∏ i ∈ range d, (x - (r+1+(i : ℝ)))

theorem core_eval (r d : ℕ) (x : ℝ) :
    (core r d).eval x = value r d x - height r d := by
  simp [core,value,tail,eval_prod]

theorem root_iff (r d : ℕ) (x : ℝ) :
    (poly r d).eval x = 0 ↔
      (∃ i : ℕ, i < r ∧ x = i + (1 : ℝ)) ∨ value r d x = height r d := by
  have g := height_pos r d
  have f : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  simp [poly,strip,eval_prod,prod_eq_zero_iff,core_eval,f,g.ne',sub_eq_zero]

theorem core_monic (r d : ℕ) : (core r d).Monic ∧ (core r d).natDegree = d+1 := by
  have u := monic_prod_of_monic (range d) (fun i => (X : ℝ[X]) - C ((r : ℝ)+1+i))
    (fun _ _ => monic_X_sub_C _)
  have e : (X * tail r d).natDegree = d+1 := by
    rw [mul_comm, tail,natDegree_mul_X u.ne_zero,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one]
  unfold core
  refine ⟨(monic_X.mul u).sub_of_left ?_, by rw [natDegree_sub_C,e]⟩
  apply lt_of_le_of_lt degree_C_le
  unfold tail at e
  rw [degree_eq_natDegree (monic_X.mul u).ne_zero,e]
  exact_mod_cast Nat.succ_pos _

theorem split_iff (r d : ℕ) :
    (poly r d).Splits ↔ (core r d).Splits := by
  have u : (strip r).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have g := height_pos r d
  have f : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have c : C (1 / ((r.factorial : ℝ)*height r d)) ≠ 0 := by simp [f,g.ne']
  rw [poly,splits_mul (mul_ne_zero c u.ne_zero) (core_monic r d).1.ne_zero]
  exact and_iff_right ((Splits.C _).mul (Splits.prod (fun _ _ => Splits.X_sub_C _)))
end Up
