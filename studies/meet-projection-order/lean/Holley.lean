import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Basic.Real.Basic

open Finset

namespace MeetProjection

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Compare a nonnegative increasing function under two unnormalized weights. -/
theorem holley_test (r p f : Finset ι → ℝ)
    (hr : ∀ x, 0 ≤ r x) (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (hm : Monotone f)
    (hc : ∀ x y, r x * p y ≤ r (x ∩ y) * p (x ∪ y)) :
    (∑ x, r x * f x) * (∑ y, p y) ≤ (∑ x, r x) * ∑ y, p y * f y := by
  refine four_functions_theorem_univ (fun x => r x * f x) p r (fun y => p y * f y)
    (fun x => mul_nonneg (hr x) (hf x)) hp hr (fun y => mul_nonneg (hp y) (hf y)) ?_
  intro x y
  calc
    r x * f x * p y = r x * p y * f x := mul_right_comm _ _ _
    _ ≤ r (x ∩ y) * p (x ∪ y) * f (x ∪ y) :=
      mul_le_mul (hc x y) (hm le_sup_left) (hf x) (mul_nonneg (hr _) (hp _))
    _ = r (x ∩ y) * (p (x ∪ y) * f (x ∪ y)) := mul_assoc _ _ _

end MeetProjection
