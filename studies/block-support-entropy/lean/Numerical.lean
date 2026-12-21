import ConvexBit

/-! # A rational upper bound on the binary entropy deficit -/

namespace BlockBound

theorem beta_log : beta = (3 / 4) * Real.log 3 - Real.log 2 := by
  unfold beta Real.binEntropy
  rw [show 1 - (1 : ℝ) / 4 = 3 / 4 by norm_num, Real.log_inv, Real.log_inv,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  ring

set_option exponentiation.threshold 512 in
/-- The integer comparison avoids any numerical evaluation of logarithms. -/
theorem beta_upper_exact : beta ≤ (77 / 408) * Real.log 2 := by
  have hn : (3 : ℕ) ^ 306 < 2 ^ 485 := by decide
  have compare_logs (m n : ℕ) (h : (3 : ℕ) ^ m < 2 ^ n) :
      (m : ℝ) * Real.log 3 < n * Real.log 2 := by
    have hr : (3 : ℝ) ^ m < 2 ^ n := by exact_mod_cast h
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) hr
  have hlog := compare_logs 306 485 hn
  norm_num at hlog
  rw [beta_log]
  linarith only [hlog]

theorem beta_upper_fine : beta ≤ (18873 / 100000) * Real.log 2 :=
  beta_upper_exact.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.log_nonneg (by norm_num)))

theorem beta_upper : beta ≤ (189 / 1000) * Real.log 2 :=
  beta_upper_fine.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.log_nonneg (by norm_num)))

end BlockBound
