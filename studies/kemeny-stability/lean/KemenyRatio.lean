import ForestPoly
import Moments

/-! Conversion between random-map moments and the characteristic polynomial. -/

namespace Kemeny
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The coefficient ratio for Kemeny's constant with hitting time zero on the
diagonal. Its probabilistic interpretation requires a nonzero linear coefficient. -/
noncomputable def constant (P : V → V → ℝ) : ℝ :=
  (forestPoly P).coeff 2 / (forestPoly P).coeff 1

theorem one_mass_coeff {P : V → V → ℝ} (hp : Law P) :
    oneMass P = (forestPoly P).coeff 1 := by
  rw [forest_one]
  simp_rw [cut_det hp]
  rw [Finset.sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl ?_
  intro f _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem two_mass_coeff {P : V → V → ℝ} (hp : Law P) :
    twoMass P = 2 * (forestPoly P).coeff 2 := by
  rw [forest_two]
  have key (i j : V) :
      (if i ≠ j then (cut P {i,j}).det else 0) =
        ∑ f : V → V, wt P f * (if i ≠ j ∧ Hits f {i,j} then (1 : ℝ) else 0) := by
    by_cases h : i ≠ j <;> simp [h, cut_det hp]
  simp_rw [key]
  simp_rw [Finset.sum_comm (s := (univ : Finset V)) (t := (univ : Finset (V → V)))]
  simp only [twoMass, pairs, mul_sum]

theorem excess_eq {P : V → V → ℝ} (hp : Law P) :
    excess P = 2 * constant P - (Fintype.card V - 1 : ℝ) := by
  rw [excess, constant, one_mass_coeff hp, two_mass_coeff hp, mul_div_assoc]

end Kemeny
