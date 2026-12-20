import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
open PowerSeries

open Finset
namespace EulerGamma
noncomputable section
abbrev Series := PowerSeries ℝ
def E (c : ℝ) : Series := rescale c (exp ℝ)
def row (f : Series) (n : ℕ) := coeff n f * n.factorial
def mulE (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * c^(n-k) * f k

@[simp] theorem coeffE (c : ℝ) (n : ℕ) :
    coeff n (E c) = c^n / (n.factorial : ℝ) := by
  rw [E,coeff_rescale,coeff_exp]
  simp [div_eq_mul_inv]

@[simp] theorem constE (c : ℝ) : constantCoeff (E c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff,coeffE]
  simp

theorem addE (c d : ℝ) : E c * E d = E (c+d) := exp_mul_exp_eq_exp_add _ _

theorem diffE (c : ℝ) : derivative (E c) = C c * E c := by
  ext n
  rw [coeff_derivative,coeffE,coeff_C_mul,coeffE,pow_succ,Nat.factorial_succ]
  push_cast
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem prod (f g : Series) :
    derivative (f*g) = derivative f * g + f * derivative g := by
  rw [Derivation.leibniz]
  simp [smul_eq_mul,mul_comm,add_comm]

theorem zeroRow (f : Series) : row f 0 = constantCoeff f := by
  simp [row,coeff_zero_eq_constantCoeff]

theorem stepRow (f : Series) (n : ℕ) : row f (n+1) = row (derivative f) n := by
  simp only [row,coeff_derivative,Nat.factorial_succ]
  push_cast
  ring

@[simp] theorem addRow (f g : Series) (n : ℕ) : row (f+g) n = row f n + row g n := by
  simp [row,add_mul]
@[simp] theorem scaleRow (c : ℝ) (f : Series) (n : ℕ) : row (C c*f) n = c * row f n := by
  simp [row,coeff_C_mul,mul_assoc]

theorem binomial (c : ℝ) (f : Series) (n : ℕ) : row (f*E c) n = mulE c (row f) n := by
  unfold row mulE
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j (E c)),sum_mul]
  apply sum_congr rfl
  intro k hk
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  have he : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by exact_mod_cast h
  rw [coeffE,← he]
  have hn : ((n-k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

end
end EulerGamma
