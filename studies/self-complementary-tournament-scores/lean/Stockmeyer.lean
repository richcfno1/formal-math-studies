import Analysis
import Landau
import Estimates
namespace Score

/-- Real two-sided bounds with a common scale, simultaneously for both counts. -/
theorem stockmeyer :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      let g := (2:ℝ)^n / Real.sqrt (Real.sqrt ((n:ℝ)^3))
      c * g ≤ (SCS n:ℝ) ∧ (SCS n:ℝ) ≤ C * g ∧
      c * g ≤ (SSCS n:ℝ) ∧ (SSCS n:ℝ) ≤ C * g := by
  obtain ⟨a,b,ha,hb,u⟩ := order_real SCS (order_of_bounds A SCS estimates scs_bounds)
  obtain ⟨c,d,hc,hd,v⟩ := order_real SSCS (order_of_bounds A SSCS estimates sscs_bounds)
  refine ⟨min a c,max b d,lt_min ha hc,lt_max_of_lt_left hb,?_⟩
  intro n hn g
  have h : 0 ≤ g := by unfold g; positivity
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left a c) h).trans (u n hn).1,
    (u n hn).2.trans (mul_le_mul_of_nonneg_right (le_max_left b d) h),
    (mul_le_mul_of_nonneg_right (min_le_right a c) h).trans (v n hn).1,
    (v n hn).2.trans (mul_le_mul_of_nonneg_right (le_max_right b d) h)⟩

/-- Explicit rational constants, in integer fourth-power form. -/
theorem explicit (n : ℕ) (hn : 4 ≤ n) :
    (2^n)^4 ≤ 268435456*n^3*SCS n^4 ∧ n^3*SCS n^4 ≤ 268435456*(2^n)^4 ∧
    (2^n)^4 ≤ 268435456*n^3*SSCS n^4 ∧ n^3*SSCS n^4 ≤ 268435456*(2^n)^4 :=
  ⟨left_transfer estimates (scs_bounds n hn).1 hn,
   right_transfer estimates (scs_bounds n hn).2 hn,
   left_transfer estimates (sscs_bounds n hn).1 hn,
   right_transfer estimates (sscs_bounds n hn).2 hn⟩
end Score
