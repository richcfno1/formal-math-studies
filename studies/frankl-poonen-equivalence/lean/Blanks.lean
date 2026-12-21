import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Repeating a finite sample and adjoining one blank outcome. The original strict
gap scales quadratically, while pairs involving the blank contribute at most
a linear error.
-/

namespace StrictMajority

variable {J : Type} [Fintype J]

def addBlank {α : Type} (d : α) (a : J → α) (r : ℕ) : Option (Fin r × J) → α
  | none => d
  | some x => a x.2

def pairBlank (M : ℝ) (g : J → J → ℝ) (r : ℕ) :
    Option (Fin r × J) → Option (Fin r × J) → ℝ
  | some x, some y => g x.2 y.2
  | _, _ => M

theorem sum_addBlank (f : J → ℝ) (r : ℕ) :
    (∑ a, addBlank 0 f r a) = r * ∑ a, f a := by
  simp [Fintype.sum_option, Fintype.sum_prod_type, addBlank]

theorem sum_pairBlank (M : ℝ) (g : J → J → ℝ) (r : ℕ) :
    (∑ a, ∑ b, pairBlank M g r a b) =
      (1 + 2 * (r : ℝ) * Fintype.card J) * M + (r : ℝ) ^ 2 * ∑ a, ∑ b, g a b := by
  simp [Fintype.sum_option, Fintype.sum_prod_type, pairBlank, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem blank_gap (f : J → ℝ) (g : J → J → ℝ) (M : ℝ)
    (hh : (∑ a, ∑ b, g a b) < (Fintype.card J : ℝ) * ∑ a, f a) :
    ∃ r : ℕ, 0 < r ∧
      (∑ a, ∑ b, pairBlank M g r a b) <
      (Fintype.card (Option (Fin r × J)) : ℝ) * ∑ a, addBlank 0 f r a := by
  let D := (Fintype.card J : ℝ) * (∑ a, f a) - ∑ a, ∑ b, g a b
  have hd : 0 < D := sub_pos.mpr hh
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 ((|M| + 2 * Fintype.card J * M - ∑ a, f a) / D))
  obtain ⟨ho, hb⟩ := max_lt_iff.mp hr
  have hp : (0 : ℝ) < r := zero_lt_one.trans ho
  have hq := mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mp hb) hp
  have hm := mul_le_mul_of_nonneg_right ho.le (abs_nonneg M)
  refine ⟨r, by exact_mod_cast hp, ?_⟩
  rw [sum_pairBlank, sum_addBlank, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  push_cast
  unfold D at hq
  nlinarith only [hq, hm, le_abs_self M]

theorem blank_strict (p : J → ℝ) (r : ℕ)
    (hh : 2 * ∑ a, p a ≤ (Fintype.card J : ℝ)) :
    2 * ∑ a, addBlank 0 p r a < (Fintype.card (Option (Fin r × J)) : ℝ) := by
  rw [sum_addBlank, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)]

end StrictMajority
