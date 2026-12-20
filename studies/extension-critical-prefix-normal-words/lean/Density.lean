import Failures

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem few_bad (n : ℕ) {T : ℝ} (ht : 20000 ≤ T) (hn : (n:ℝ) ≤ exp T) :
    ((n:ℝ)+1)^2 * exp (-3*T^2) ≤ 1/2 := by
  have e : (n:ℝ)+1 ≤ 2*exp T := by linarith [add_one_le_exp T]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2)
    (exp_pos _).le)
  have big : 8 ≤ exp (3*T^2-2*T) := by nlinarith [add_one_le_exp (3*T^2-2*T)]
  rw [mul_pow,← exp_natCast_mul, mul_assoc,← exp_add]
  norm_num
  rw [show 2*T + -(3*T^2) = -(3*T^2-2*T) by ring,exp_neg,← div_eq_mul_inv]
  rw [div_le_iff₀ (exp_pos _)]
  linarith

theorem small_energy (n : ℕ) {T : ℝ} (ht : 20000 ≤ T) (hn : (n:ℝ) ≤ exp T) :
    (∑ i : Fin n, bias (100*T) i ^ 2) ≤ T^4 := by
  have nonneg : 0 ≤ T := by linarith
  have upper : log n ≤ T := by
    by_cases e : n = 0
    · simp [e,nonneg]
    exact (log_le_iff_le_exp (by positivity)).mpr hn
  apply le_trans (bias_square (D := 100*T) (by positivity) n)
  calc
    _ = T^2 * (10000*(1+log n)) := by ring
    _ ≤ T^2 * T^2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ = _ := by ring

theorem tilted_density {μ : Fin n → ℝ} {H : ℝ}
    (h : avg (fun w : Word n => W μ w * flag (¬ Normal w)) ≤ 1/2)
    (e : avg (fun w : Word n => W μ w ^ 2) ≤ H) :
    H ≤ 4*H^2 * prob (n := n) Normal := by
  have p (w : Word n) : 4*H * W μ w ≤
      4*H * (W μ w * flag (¬ Normal w)) +
        (W μ w ^ 2 + 4*H^2 * flag (Normal w)) := by
    by_cases hn : Normal w
    · simp only [flag_true hn,flag_false (not_not_intro hn)]
      nlinarith [sq_nonneg (W μ w-2*H)]
    rw [flag_true hn,flag_false hn]
    nlinarith [sq_nonneg (W μ w)]
  have g := avg_le p
  rw [avg_mul,W_sum,avg_add,avg_mul,avg_add,avg_mul] at g
  have np : 0 ≤ H := le_trans (avg_nonneg fun _ => sq_nonneg _) e
  unfold prob
  linarith [mul_le_mul_of_nonneg_left h np]

theorem density (n : ℕ) {T : ℝ} (ht : 20000 ≤ T) (hn : (n:ℝ) ≤ exp T) :
    exp (-2*T^4) ≤ prob (n := n) Normal := by
  have a := (failure_est n (T := T) (by linarith)).trans (few_bad n ht hn)
  have b := (W_square (n := n) (bias (100*T))).trans
    (exp_le_exp.mpr (small_energy n ht hn))
  have r := tilted_density a b
  have big : 4 ≤ exp (T^4) := by
    have : (2:ℝ)^4 ≤ T^4 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith [add_one_le_exp (T^4)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * exp (T^4)^2 by positivity)
  refine le_trans ?_ r
  rw [mul_assoc,← exp_natCast_mul,← exp_add]
  norm_num
  convert big using 1

end
end PN
