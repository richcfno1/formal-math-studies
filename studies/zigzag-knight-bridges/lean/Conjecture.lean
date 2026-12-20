import Variance
import Physical

open Finset
namespace Zigzag
noncomputable section

open Filter Topology

theorem alpha_eq : alpha = (1+Real.sqrt 5)/(2*Real.sqrt 5) := by
  have h : Real.sqrt 5 ≠ 0 := by positivity
  unfold alpha q
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem correction_limit :
    Tendsto (fun n => expectedSteps n - alpha*n) atTop (𝓝 beta) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨c,h⟩ := mean_correction
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (tendsto_const_div_atTop_nhds_zero_nat c)
  exact (eventually_ge_atTop 5).mono fun n hn => by
    rw [Real.norm_eq_abs,sub_sub]
    exact h n hn

theorem rate_limit :
    Tendsto (fun n => expectedSteps n / n) atTop (𝓝 alpha) := by
  have h := correction_limit.mul (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have H := h.add_const alpha
  rw [mul_zero,zero_add] at H
  apply H.congr'
  refine (eventually_ge_atTop 5).mono fun n hn => ?_
  have h0 : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Baril, Hassler, Kirgizov and Ramírez, ECA 5:1 (2025), Conjecture 3.1.
Here n is horizontal size and the random variable is the number of steps. -/
theorem conjecture_3_1 :
    Tendsto (fun n : ℕ => expectedSteps n /
      ((1+Real.sqrt 5)/(2*Real.sqrt 5) * n)) atTop (𝓝 1) := by
  have h0 : alpha ≠ 0 := by unfold alpha; have := q_pos; positivity
  have H := rate_limit.div_const alpha
  rw [div_self h0] at H
  rw [← alpha_eq]
  exact H.congr (fun n => by ring)

theorem conjecture_by_paths :
    Tendsto (fun n : ℕ => pathMean n /
      ((1+Real.sqrt 5)/(2*Real.sqrt 5) * n)) atTop (𝓝 1) := by
  simp_rw [pathMean_eq]
  exact conjecture_3_1

end
end Zigzag
