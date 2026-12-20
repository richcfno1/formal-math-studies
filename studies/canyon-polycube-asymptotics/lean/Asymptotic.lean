import Deflate

open Finset
namespace Canyon

open Filter Topology

noncomputable def model (n : ℕ) : ℝ := 2^n + gold*phi^n + alpha*beta^n
noncomputable def number (n : ℕ) : ℝ := (rect n).card

theorem model_min (n : ℕ) : beta^n ≤ (2:ℝ)^n ∧ (2:ℝ)^n ≤ model n := by
  have p : 0 < beta := by linarith [beta_bounds.1]
  have g : 0 < gold := by linarith [golden.2.2.2.1]
  have r : 0 < phi := by linarith [golden.2.1]
  have a : 0 < alpha := by linarith [decimal_bounds.2.1]
  unfold model
  exact ⟨pow_le_pow_left₀ p.le (by linarith [beta_bounds.2]) _,
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)⟩

theorem basic_limit : Tendsto (fun n : ℕ => model n / 2^n) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ phi/2 by linarith [golden.2.1]) (show phi/2 < 1 by linarith [golden.2.2.1])
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ beta/2 by linarith [beta_bounds.1]) (show beta/2 < 1 by linarith [beta_bounds.2])
  have u := ((tendsto_const_nhds (x:=(1:ℝ))).add (h.const_mul gold)).add (g.const_mul alpha)
  simp only [mul_zero,add_zero] at u
  apply u.congr'
  filter_upwards with n
  simp only [model,div_pow]
  field_simp

theorem approx (n : ℕ) (h : 1 ≤ n) :
    |number n - model n| ≤ 330*(n:ℝ)^4*1.5^n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h
  have u : 2 * (ways 0 n : ℝ) = 2^n := by
    cases n with
    | zero => omega
    | succ n => rw [comp,pow_succ'];push_cast;rfl
  have g : |number n - base n| ≤ 20*((n:ℝ)+1)^4*1.5^n := by
    have hu := mul_le_mul_of_nonneg_right (main_estimate n)
      (show 0 ≤ (1.5:ℝ)^n by positivity)
    rw [mul_assoc,← mul_pow,show q*1.5=1 by unfold q;norm_num,one_pow,mul_one] at hu
    exact hu
  have e : number n - model n = number n - base n + e1 n + e2 n := by
    unfold model base e1 e2 C
    rw [u]
    ring
  have r : ((n:ℝ)+1)^4 ≤ (2*n)^4 := by gcongr;linarith
  have b : (1:ℝ) ≤ 1.5^n := one_le_pow₀ (by norm_num)
  have c := one_le_pow₀ (n:=4) hn
  rw [e]
  calc
    _ ≤ |number n - base n| + |e1 n| + |e2 n| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 20*(2*(n:ℝ))^4*1.5^n + 4 + 5*1.5^n := by
      have f := bound1 n
      have k := bound2 n
      exact add_le_add (add_le_add (g.trans (by gcongr)) f) k
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right c (show (0:ℝ) ≤ 1.5^n by positivity)]

theorem error_limit (f : ℕ → ℝ) (h : ∀ n, beta^n ≤ f n) :
    Tendsto (fun n : ℕ => (number n - model n)/f n) atTop (𝓝 0) := by
  have p : 0 < beta := by linarith [beta_bounds.1]
  have u := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show 0 ≤ (1.5:ℝ)/beta by positivity) (by rw [div_lt_one p];exact beta_bounds.1)).const_mul 330
  rw [mul_zero] at u
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun n => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have g : 0 < f n := lt_of_lt_of_le (by positivity) (h n)
  simp only [Function.comp_apply,abs_div,abs_of_pos g,div_pow]
  have w := div_le_div₀ (by positivity) (approx n hn) (by positivity) (h n)
  exact w.trans_eq (by ring)

theorem three_terms :
    Tendsto (fun n : ℕ => (number n - 2^n - gold*phi^n)/beta^n) atTop (𝓝 alpha) := by
  have p : 0 < beta := by linarith [beta_bounds.1]
  have u := (error_limit (fun n => beta^n) (fun _ => le_rfl)).add
    (tendsto_const_nhds (x:=alpha))
  rw [zero_add] at u
  apply u.congr'
  filter_upwards with n
  simp only [model]
  field_simp
  ring

theorem asymptotic :
    Tendsto (fun n : ℕ => number n / model n) atTop (𝓝 1) := by
  have u := (error_limit model (fun n => (model_min n).1.trans (model_min n).2)).add
    (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_add] at u
  apply u.congr'
  filter_upwards with n
  have p : 0 < model n := lt_of_lt_of_le (by positivity) (model_min n).2
  rw [sub_div,div_self p.ne',sub_add_cancel]

end Canyon
