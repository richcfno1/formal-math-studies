import Gaussian

open Finset
namespace Zigzag
noncomputable section

open Filter Topology

/-- The population variance under the uniform measure on paths. -/
def variance (n : ℕ) := avg n fun i => ((i:ℝ)-expectedSteps n)^2

theorem centered_one {n : ℕ} (hn : 5 ≤ n) :
    centeredMoment n 1 = (expectedSteps n-alpha*n) / Real.sqrt n := by
  have h := (mass_pos hn).ne'
  unfold centeredMoment expectedSteps avg
  simp only [pow_one,div_eq_mul_inv,mul_sub,← mul_assoc,← sum_mul,sum_sub_distrib]
  unfold mass at h ⊢
  field_simp

theorem variance_relation {n : ℕ} (hn : 5 ≤ n) :
    variance n / n = centeredMoment n 2 - centeredMoment n 1 ^ 2 := by
  rw [centered_one hn]
  have h0 := (mass_pos hn).ne'
  have h1 : (n:ℝ) ≠ 0 := by positivity
  have h2 : Real.sqrt n ^ 2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have he : ∑ i ∈ range (n+1), W n i * i = expectedSteps n * mass n := by
    rw [expectedSteps,avg,div_mul_cancel₀ _ h0]
  have hs (c : ℝ) :
      (∑ i ∈ range (n+1), W n i * ((i:ℝ)-c)^2) =
      (∑ i ∈ range (n+1), W n i * (i:ℝ)^2) - 2*(expectedSteps n*mass n)*c +
        mass n * c^2 := by
    rw [← he,mul_assoc 2, sum_mul,mul_sum,mass,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold variance centeredMoment avg
  simp only [div_pow,h2]
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,hs]
  field_simp
  ring

theorem variance_limit :
    Tendsto (fun n => variance n / n) atTop (𝓝 (q^3)) := by
  have h := (gaussian_moments 2).sub ((gaussian_moments 1).pow 2)
  norm_num [gauss] at h
  exact h.congr' ((eventually_ge_atTop 5).mono fun _ hn => (variance_relation hn).symm)

end
end Zigzag
