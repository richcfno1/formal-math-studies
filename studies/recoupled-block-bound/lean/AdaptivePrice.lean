import Prices
import Info

namespace BlockBound
open Finset

variable {Ω I E : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]
  [Fintype E] [Nonempty E]

/-- Adding a uniform mass to the empirical law caps each logarithmic cost at
the chosen threshold. The last term accounts for normalization. -/
theorem capped_info (S : Ω → Finset I) (Y : E → Finset I) (r : E → ℝ) (b : ℝ)
    (pos : ∀ z, 0 < count S (Y z))
    (hr : ∀ z, Real.log (Fintype.card Ω) - Real.log (count S (Y z)) ≤ r z) :
    info Y ≤ mean (fun z => min (r z) b) +
      Real.log (1 + (Fintype.card (Finset I) : ℝ) * Real.exp (-b)) := by
  let q := fun s => (count S s : ℝ) / Fintype.card Ω + Real.exp (-b)
  let Z := 1 + (Fintype.card (Finset I) : ℝ) * Real.exp (-b)
  have hn : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp (s : Finset I) : 0 < q s :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hn.le) (Real.exp_pos _)
  have hZ : 0 < Z := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have norm : (∑ s ∈ univ.image Y, q s) ≤ Z := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => (hp s).le)).trans_eq ?_
    unfold q Z
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, total_count, mul_inv_cancel₀ hn.ne']
  have cap (z : E) : -Real.log (q (Y z)) ≤ min (r z) b := by
    apply le_min
    · have hc : 0 < (count S (Y z) : ℝ) := Nat.cast_pos.mpr (pos z)
      have he : (count S (Y z) : ℝ) / Fintype.card Ω ≤ q (Y z) :=
        le_add_of_nonneg_right (Real.exp_pos _).le
      have h := neg_le_neg (Real.log_le_log (div_pos hc hn) he)
      rw [Real.log_div hc.ne' hn.ne', neg_sub] at h
      exact h.trans (hr z)
    · have he : Real.exp (-b) ≤ q (Y z) :=
        le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) hn.le)
      simpa only [Real.log_exp, neg_neg] using neg_le_neg (Real.log_le_log (Real.exp_pos _) he)
  refine (info_gibbs Y q Z hZ (fun z => hp (Y z)) norm).trans ?_
  calc
    _ ≤ mean (fun z => min (r z) b + Real.log Z) := by
      apply mean_le
      intro z
      rw [sub_eq_add_neg, add_comm]
      exact add_le_add (cap z) le_rfl
    _ = _ := by rw [mean_plus, mean_const]

end BlockBound
