import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Fintype.Card

/-! # The power mean inequality with denominators cleared

The only estimate is the two-term rearrangement inequality. Summing it
over ordered pairs gives the induction step entirely in natural numbers.
-/

namespace TracePower

theorem pair_step (x y r : ℕ) :
    x ^ r * y + y ^ r * x ≤ x ^ (r + 1) + y ^ (r + 1) := by
  rw [pow_succ, pow_succ]
  rcases le_total x y with h | h
  · exact mul_add_mul_le_mul_add_mul (Nat.pow_le_pow_left h r) h
  · rw [add_comm, add_comm (x ^ r * x)]
    exact mul_add_mul_le_mul_add_mul (Nat.pow_le_pow_left h r) h

theorem moment_step {Ω : Type} [Fintype Ω] (f : Ω → ℕ) (r : ℕ) :
    (∑ x, f x ^ r) * (∑ x, f x) ≤ (∑ x, f x ^ (r + 1)) * Fintype.card Ω := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => pair_step (f x) (f y) r
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [two_mul, two_mul]
  simpa only [mul_comm] using h

theorem power_mean {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℕ) (r : ℕ) :
    (∑ x, f x) ^ r * Fintype.card Ω ≤ (∑ x, (f x) ^ r) * (Fintype.card Ω) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = ((∑ x, f x) ^ r * Fintype.card Ω) * (∑ x, f x) := by
        rw [pow_succ, mul_right_comm]
      _ ≤ ((∑ x, f x ^ r) * Fintype.card Ω ^ r) * (∑ x, f x) :=
        Nat.mul_le_mul_right _ ih
      _ = ((∑ x, f x ^ r) * (∑ x, f x)) * Fintype.card Ω ^ r := mul_right_comm _ _ _
      _ ≤ ((∑ x, f x ^ (r + 1)) * Fintype.card Ω) * Fintype.card Ω ^ r :=
        Nat.mul_le_mul_right _ (moment_step f r)
      _ = _ := by rw [pow_succ (Fintype.card Ω), mul_right_comm, mul_assoc]

end TracePower
