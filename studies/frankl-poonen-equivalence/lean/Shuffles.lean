import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace StrictMajority

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Every symbol occurs equally often at a fixed position in the list of permutations. -/
theorem shuffle_sum (f : J → ℝ) (j : J) :
    (Fintype.card J : ℝ) * (∑ e : Equiv.Perm J, f (e j)) =
      (Fintype.card (Equiv.Perm J) : ℝ) * ∑ a, f a := by
  have same (a : J) : (∑ e : Equiv.Perm J, f (e j)) = ∑ e : Equiv.Perm J, f (e a) := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j a))
    intro e
    change f (e j) = f (e (Equiv.swap j a a))
    rw [Equiv.swap_apply_right]
  calc
    _ = ∑ _a : J, ∑ e : Equiv.Perm J, f (e j) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ a : J, ∑ e : Equiv.Perm J, f (e a) := Finset.sum_congr rfl fun a _ => same a
    _ = ∑ e : Equiv.Perm J, ∑ a, f a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Equiv.sum_comp e f
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If the diagonal is large but the total average is small, every ordered
pair of distinct positions has small average after a uniform permutation. -/
theorem shuffle_lt (f : J → ℝ) (g : J → J → ℝ) (hd : ∀ j, f j ≤ g j j)
    (hlt : (∑ a, ∑ b, g a b) < (Fintype.card J : ℝ) * ∑ a, f a)
    {j k : J} (hne : j ≠ k) :
    (∑ e : Equiv.Perm J, g (e j) (e k)) < ∑ e : Equiv.Perm J, f (e j) := by
  by_contra h
  have every (b : J) : (∑ e : Equiv.Perm J, f (e j)) ≤ ∑ e : Equiv.Perm J, g (e j) (e b) := by
    by_cases hb : j = b
    · subst b
      exact Finset.sum_le_sum fun e _ => hd (e j)
    · apply (not_lt.mp h).trans_eq
      apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k b))
      intro e
      change g (e j) (e k) = g (e (Equiv.swap k b j)) (e (Equiv.swap k b b))
      rw [Equiv.swap_apply_of_ne_of_ne hne hb, Equiv.swap_apply_right]
  have hsum : (Fintype.card J : ℝ) * (∑ e : Equiv.Perm J, f (e j)) ≤
      ∑ e : Equiv.Perm J, ∑ b, g (e j) b := by
    calc
      _ = ∑ _b : J, ∑ e : Equiv.Perm J, f (e j) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ b : J, ∑ e : Equiv.Perm J, g (e j) (e b) :=
        Finset.sum_le_sum fun b _ => every b
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Equiv.sum_comp e (g (e j))
  rw [shuffle_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (Fintype.card J))
  rw [shuffle_sum (fun a => ∑ b, g a b) j, mul_left_comm] at hmul
  exact (mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr (Fintype.card_pos
    (α := Equiv.Perm J)))).not_ge hmul

end StrictMajority
