import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R]

def L (A B : R) : R[X] := C A - C B * X

def P (c : ℕ → R) (A B : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X + C (c 0)
  | n+2 => (X + C (c (n+1))) * P c A B (n+1) - L A B * P c A B n

def Q (c : ℕ → R) (A B : R) : ℕ → R[X]
  | 0 => 1
  | n+1 => P c A B (n+1) + C B * P c A B n

def T (c : ℕ → R) (A B : R) (n j : ℕ) := L A B ^ (n-j) * P c A B j

end Barry
