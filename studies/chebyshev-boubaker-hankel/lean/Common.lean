import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.PowerSeries.Substitution

open Finset PowerSeries
noncomputable section
namespace Boubaker
variable {R : Type*} [CommRing R]

def H (F : PowerSeries R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => coeff (i.val+j.val) F

def hankel (F : PowerSeries R) (n : ℕ) := (H F (n+1)).det

end Boubaker
