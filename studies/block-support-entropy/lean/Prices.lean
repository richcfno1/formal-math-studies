import Means

namespace BlockBound
open Finset
noncomputable section

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

def joinLabels (S : Ω → Finset I) (xy : Ω × Ω) := S xy.1 ∪ S xy.2

def price (S : Ω → Finset I) (s : Finset I) :=
  (count S s : ℝ) / Fintype.card Ω + 1 / (Fintype.card (Finset I) : ℝ)

theorem total_count (S : Ω → Finset I) :
    ∑ s, count S s = Fintype.card Ω := by
  have e (s) : count S s = ∑ x : Ω, if S x = s then 1 else 0 := by
    simp [count]
  simp_rw [e]
  rw [sum_comm]
  simp

theorem price_pos (S : Ω → Finset I) (s : Finset I) : 0 < price S s := by
  have hp : (0:ℝ) < Fintype.card (Finset I) := Nat.cast_pos.mpr Fintype.card_pos
  unfold price
  exact add_pos_of_nonneg_of_pos (by positivity) (one_div_pos.mpr hp)

theorem price_norm [Nonempty Ω] (S : Ω → Finset I) :
    ∑ s, price S s ≤ 2 := by
  unfold price
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, total_count]
  have a : ((Fintype.card Ω : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have b : (Fintype.card (Finset I) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv_cancel₀ a, one_mul, mul_inv_cancel₀ b]
  norm_num

theorem price_cap (S : Ω → Finset I) (s : Finset I) :
    -Real.log (price S s) ≤ Fintype.card I * Real.log 2 := by
  have le : 1 / (Fintype.card (Finset I) : ℝ) ≤ price S s := by
    unfold price
    exact le_add_of_nonneg_left (by positivity)
  have hp : (0:ℝ) < Fintype.card (Finset I) := Nat.cast_pos.mpr Fintype.card_pos
  have q := neg_le_neg (Real.log_le_log (one_div_pos.mpr hp) le)
  simpa only [one_div, Real.log_inv, neg_neg, Fintype.card_finset,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using q

theorem price_le [Nonempty Ω] (S : Ω → Finset I) (s : Finset I) (p : 0 < count S s) :
    -Real.log (price S s) ≤ Real.log (Fintype.card Ω) - Real.log (count S s) := by
  have le : (count S s : ℝ) / Fintype.card Ω ≤ price S s :=
    le_add_of_nonneg_right (by positivity)
  have hp : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have q := neg_le_neg (Real.log_le_log (div_pos (Nat.cast_pos.mpr p) hp) le)
  rw [Real.log_div (by positivity) (by positivity), neg_sub] at q
  exact q

omit [Fintype I] in
theorem support_count_pos (S : Ω → Finset I) (x : Ω) : 0 < count S (S x) :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem cell_sq {R a L b : ℝ} (ha : a ≤ R) (cap : a ≤ b) (pos : 0 ≤ R)
    (le : R ≤ L) : R ^ 2 ≤ (L + b) * R - L * a := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right cap pos]

end
end BlockBound
