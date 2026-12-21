import SlopeDefs

namespace Slope

/-- Round the requested logarithmic ratio up strictly. The cost of rounding
and the fixed additive error cannot absorb a positive gap for all powers. -/
theorem transfer_arithmetic {M r h : ℕ} {q : ℝ} (hq : 0 ≤ q) (hh : 2 ≤ h) (hm : h ≤ M)
    (bound : ∀ a b : ℕ, 0 < a → (a : ℝ) * Real.log M < ((a : ℝ) + b) * Real.log h →
      (a : ℝ) * ((h : ℝ) - 1)^2 ≤
        (r : ℝ) * (q * ((a : ℝ) + b) * h + ((h : ℝ) - 1))) :
    ((h : ℝ) - 1)^2 * Real.log h ≤ q * h * r * Real.log M := by
  have hh' : (1 : ℝ) < h := by exact_mod_cast (show 1 < h by omega)
  have hh0 : (0 : ℝ) < h := by linarith
  have hl := Real.log_pos hh'
  have hlog := Real.log_le_log hh0 (Nat.cast_le.mpr hm)
  have hM : 0 < Real.log M := hl.trans_le hlog
  by_contra! he
  have hd := sub_pos.mpr he
  obtain ⟨a, ha⟩ := exists_nat_gt
    ((r : ℝ) * (q * h + ((h : ℝ) - 1)) * Real.log h /
      (((h : ℝ) - 1)^2 * Real.log h - q * h * r * Real.log M))
  have he' := (div_lt_iff₀ hd).mp ha
  have ha0 : 0 < a := by
    have h1 : 0 < (h : ℝ) - 1 := sub_pos.mpr hh'
    have ha' : 0 < (a : ℝ) := lt_of_le_of_lt (by positivity) ha
    exact_mod_cast ha'
  let z := (a : ℝ) * Real.log M / Real.log h
  let c := ⌊z⌋₊ + 1
  have hlow : (a : ℝ) * Real.log M < (c : ℝ) * Real.log h := by
    apply (div_lt_iff₀ hl).mp
    simpa only [c, z, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one z
  have hhigh : (c : ℝ) * Real.log h ≤ (a : ℝ) * Real.log M + Real.log h := by
    have hz : 0 ≤ z := div_nonneg (by positivity) hl.le
    have hf : (⌊z⌋₊ : ℝ) * Real.log h ≤ (a : ℝ) * Real.log M :=
      (le_div_iff₀ hl).mp (Nat.floor_le hz)
    simp only [c, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add_left hf _
  have hac : a ≤ c := by
    have hw := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) a)
    exact Nat.cast_le.mp (lt_of_mul_lt_mul_right (hw.trans_lt hlow) hl.le).le
  have hsum : (a : ℝ) + ↑(c - a) = (c : ℝ) := by rw [Nat.cast_sub hac]; ring
  have hb := bound a (c - a) ha0 (by rw [hsum]; exact hlow)
  rw [hsum] at hb
  have h1 := mul_le_mul_of_nonneg_right hb hl.le
  have h2 := mul_le_mul_of_nonneg_left hhigh
    (show 0 ≤ q * h * (r : ℝ) by positivity)
  linarith only [he', h1, h2]

/-- Bound the loss in replacing log h by log M using the tangent at one. -/
theorem linear_estimate {M r h : ℕ} {q : ℝ} (hh : 2 ≤ h) (hm : h ≤ M)
    (bound : ((h : ℝ) - 1)^2 * Real.log h ≤ q * h * r * Real.log M) :
    (h : ℝ) ≤ q * r + 2 + M / Real.log M := by
  have hh' : (1 : ℝ) < h := by exact_mod_cast (show 1 < h by omega)
  have hh0 : (0 : ℝ) < h := by linarith
  have hm' : (h : ℝ) ≤ M := Nat.cast_le.mpr hm
  have hm0 := hh0.trans_le hm'
  have hl := Real.log_pos hh'
  have hlog := Real.log_le_log hh0 hm'
  have hM := hl.trans_le hlog
  have hb : ((h : ℝ) - 2) * Real.log h ≤ q * r * Real.log M := by
    apply (mul_le_mul_iff_left₀ hh0).mp
    linarith only [bound, hl]
  have ht := Real.log_le_sub_one_of_pos (div_pos hm0 hh0)
  rw [Real.log_div hm0.ne' hh0.ne'] at ht
  have ht' := mul_le_mul_of_nonneg_right ht hh0.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hh0.ne', one_mul] at ht'
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ hM).mpr
  linarith only [hb, ht', hlog, hh0]

end Slope
