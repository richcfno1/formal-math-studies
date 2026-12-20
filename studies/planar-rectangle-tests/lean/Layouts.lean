import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic rectangle layouts. The two coordinates are logarithms of side sizes. -/

namespace RectTest

def X : List (ℕ × ℕ) :=
  [(2,2), (1,1), (1,1), (1,0), (1,0), (1,0), (1,0),
   (0,1), (0,1), (0,1), (0,1), (0,0)]

def Y : List (ℕ × ℕ) :=
  [(2,1), (2,1), (1,2), (1,2), (0,0), (0,0), (0,0), (0,0), (0,0),
   (0,0), (0,0), (0,0), (0,0)]

def edges (L : List (ℕ × ℕ)) : ℕ := (L.map fun z => 2^(z.1+z.2)).sum

noncomputable def value (L : List (ℕ × ℕ)) (x y : ℝ) : ℝ :=
  (L.map fun z => x^z.1 * y^z.2).sum

theorem sizes : edges X = 41 ∧ edges Y = 41 := by decide

end RectTest
