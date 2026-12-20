import Literal
import Solid

open Finset
namespace Canyon

open Filter Topology

theorem literal_growth {cut : ℤ} (c : 0 ≤ cut) :
    ¬ Tendsto (fun n : ℕ => actual cut n / 2^n) atTop (𝓝 1) := by
  intro u
  obtain ⟨n,hn,r⟩ := ((eventually_ge_atTop (5:ℕ)).and
    (u.eventually_lt_const (show (1:ℝ) < 5/4 by norm_num))).exists
  rw [div_lt_iff₀ (by positivity)] at r
  have b : (2:ℝ)^5 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  linarith [obstruction c (show 1 ≤ n by omega)]

theorem literal_refutation (cut : ℤ) (c : 0 ≤ cut) (A B : ℝ) :
    ¬ Tendsto (fun n : ℕ => actual cut n / (2^n + A*phi^n + B*beta^n)) atTop (𝓝 1) := by
  intro h
  let f := fun n : ℕ => (2:ℝ)^n + A*phi^n + B*beta^n
  have e : Tendsto (fun n => f n / 2^n) atTop (𝓝 1) := by
    have u := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ phi/2 by linarith [golden.2.1]) (show phi/2 < 1 by linarith [golden.2.2.1])
    have g := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ beta/2 by linarith [beta_bounds.1]) (show beta/2 < 1 by linarith [beta_bounds.2])
    have t := ((tendsto_const_nhds (x:=(1:ℝ))).add (u.const_mul A)).add (g.const_mul B)
    simp only [mul_zero,add_zero] at t
    apply t.congr'
    filter_upwards with n
    simp only [f,div_pow]
    field_simp
  apply literal_growth c
  have k := h.mul e
  rw [mul_one] at k
  apply k.congr'
  filter_upwards [e.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with n hn
  have p : f n ≠ 0 := by intro g;rw [g,zero_div] at hn; exact lt_irrefl _ hn
  exact div_mul_div_cancel₀ p

theorem corrected :
    Tendsto (fun n : ℕ => ((solidSet n).card:ℝ) / model n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (((solidSet n).card:ℝ) - 2^n - gold*phi^n)/beta^n)
      atTop (𝓝 alpha) ∧
    ∀ n : ℕ, 1 ≤ n → |((solidSet n).card:ℝ)-model n| ≤ 330*(n:ℝ)^4*1.5^n := by
  simp only [exact_count]
  exact ⟨asymptotic,three_terms,approx⟩

theorem conjecture13 :
    (∀ cut : ℤ, 0 ≤ cut → ¬ Tendsto
      (fun n : ℕ => ((literalSet cut n).card:ℝ)/model n) atTop (𝓝 1)) ∧
    (∀ x : ℝ, 0 < x → (x^4-x^3-x^2+x-1=0 ↔ x=beta)) ∧
    1.51287 < beta ∧ beta < 1.51288 ∧ 0.94695 < alpha ∧ alpha < 0.94696 ∧
    Tendsto (fun n : ℕ => (((solidSet n).card:ℝ) - 2^n -
      ((10-2*Real.sqrt 5)/5)*((1+Real.sqrt 5)/2)^n)/beta^n) atTop (𝓝 alpha) :=
  ⟨fun _ c => literal_false c,
   fun x hx => ⟨fun u => root_unique x hx u,by rintro rfl;exact root_eq⟩,
   by linarith [root_interval.1],by linarith [root_interval.2],
   decimal_bounds.2.1,decimal_bounds.2.2,corrected.2.1⟩

end Canyon
