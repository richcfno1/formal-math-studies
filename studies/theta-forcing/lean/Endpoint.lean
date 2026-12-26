import Dual
import Marked

/-!
The density of the two endpoints of the stationary walk, relative to
independent uniform vertices. The exponential test bound evaluates exactly
to relative entropy. Smoothing avoids taking a logarithmic test at zero.
-/

namespace Theta
open Real
noncomputable section

variable {V : Type} [Fintype V]

def joint (W : Host V) (s : Spine) (x y : V) : ℝ :=
  (deg W x / p W) * chain W (len s) (fun u => pinWeight u y) x

def jointKL (W : Host V) (s : Spine) : ℝ :=
  avg fun x => avg fun y => joint W s x y * log (joint W s x y)

theorem joint_nonneg (W : Host V) (s : Spine) (x y : V) : 0 ≤ joint W s x y := by
  have h := chain_mono W (len s) (f := fun _ => 0) (g := fun u => pinWeight u y)
    (fun u => pinWeight_lo u y) x
  rw [chain_const] at h
  exact mul_nonneg (div_nonneg (deg_lo W x) (p_lo W)) h

/-- Applying the transition to an integral commutes with averaging the
terminal variable, even at isolated states. -/
theorem trans_integral (W : Host V) (F : V → V → ℝ) (f : V → ℝ) (x : V) :
    (avg fun y => trans W (F y) x * f y) =
      trans W (fun u => avg fun y => F y u * f y) x := by
  by_cases h : deg W x = 0
  · simp only [trans, ite_eq_left h]
  simp only [trans, ite_eq_right h, step, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, avg_mul_right]
  congr 1
  simp only [← avg_mul_right]
  rw [avg_swap]
  simp only [mul_assoc, avg_mul]

variable [Nonempty V]

theorem chain_pin (W : Host V) (n : ℕ) (f : V → ℝ) (x : V) :
    (avg fun y => chain W n (fun u => pinWeight u y) x * f y) =
      chain W n f x := by
  induction n generalizing x with
  | zero =>
    classical
    simp only [chain, avg, pinWeight, ite_mul, zero_mul, Fintype.sum_ite_eq]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  | succ n ih =>
    simp only [chain]
    rw [trans_integral]
    simp only [ih]

theorem endpoint_joint (W : Host V) (s : Spine) (z : V → V → ℝ) (hp : 0 < p W) :
    endpoint W s z = p W * (avg fun x => avg fun y => joint W s x y * z x y) := by
  rw [← avg_mul]
  apply congrArg avg
  funext x
  simp only [joint, mul_assoc, avg_mul, chain_pin]
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem joint_avg (W : Host V) (s : Spine) (hp : 0 < p W) :
    (avg fun x => avg fun y => joint W s x y) = 1 := by
  have h := endpoint_joint W s (fun _ _ => 1) hp
  simp only [endpoint, chain_const, stat_const, mul_one] at h
  exact mul_left_cancel₀ hp.ne' (h.symm.trans (mul_one _).symm)

/-- Both endpoint marginals have density d/p relative to the uniform law. -/
theorem joint_row (W : Host V) (s : Spine) (x : V) :
    (avg fun y => joint W s x y) = deg W x / p W := by
  have h := chain_pin W (len s) (fun _ => 1) x
  simp only [mul_one, chain_const] at h
  simp only [joint, avg_mul, h, mul_one]

theorem joint_col (W : Host V) (s : Spine) (y : V) :
    (avg fun x => joint W s x y) = deg W y / p W := by
  have h := stat_chain W (len s) (fun u => pinWeight u y)
  simp only [joint, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, avg_mul_right]
  unfold stat at h
  rw [h]
  have hpin : (avg fun x => deg W x * pinWeight x y) = deg W y := by
    classical
    simp only [avg, pinWeight, mul_ite, mul_zero, Fintype.sum_ite_eq']
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [hpin]

/-- Smoothing by a uniform component loses at most qδ in the dual objective. -/
theorem smooth_log_test {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) :
    q * log q ≤ q * log ((q + δ) / (1 + δ)) + q * δ := by
  rcases hq.eq_or_lt with h | h
  · simp [← h]
  have h₁ : log q ≤ log (q + δ) := log_le_log h (le_add_of_nonneg_right hδ.le)
  have h₂ := log_le_sub_one_of_pos (add_pos zero_lt_one hδ)
  rw [log_div (add_pos h hδ).ne' (add_pos zero_lt_one hδ).ne', ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂]) hq

/-- From an exponential-test bound to relative entropy, including endpoint
laws that vanish on some pairs. -/
theorem endpoint_dual (W : Host V) (s : Spine) (hp : 0 < p W) (C : ℝ)
    (h : ∀ z : V → V → ℝ, (avg fun x => avg fun y => exp (z x y)) ≤ 1 →
      endpoint W s z ≤ C) :
    p W * jointKL W s ≤ C := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let z := fun x y => log ((joint W s x y + δ) / (1 + δ))
  have hd := add_pos zero_lt_one hδ
  have hz (x y : V) : exp (z x y) = (joint W s x y + δ) / (1 + δ) :=
    exp_log (div_pos (add_pos_of_nonneg_of_pos (joint_nonneg W s x y) hδ) hd)
  have hu : (avg fun x => avg fun y => exp (z x y)) ≤ 1 := by
    simp only [hz, div_eq_mul_inv, avg_mul_right, avg_add, avg_const, joint_avg W s hp]
    exact (mul_inv_cancel₀ hd.ne').le
  have hb := h z hu
  rw [endpoint_joint W s z hp] at hb
  have ha := avg_mono fun x => avg_mono fun y => smooth_log_test (joint_nonneg W s x y) hδ
  simp only [avg_add, avg_mul_right, joint_avg W s hp, one_mul] at ha
  change jointKL W s ≤ (avg fun x => avg fun y => joint W s x y * z x y) + δ at ha
  have hδ' := mul_le_of_le_one_left hδ.le (p_hi W)
  linarith only [hb, hδ', mul_le_mul_of_nonneg_left ha hp.le]

/-- The reverse implication follows from the pointwise logarithmic tangent. -/
theorem endpoint_le_KL (W : Host V) (s : Spine) (hp : 0 < p W) (z : V → V → ℝ)
    (hz : (avg fun x => avg fun y => exp (z x y)) ≤ 1) :
    endpoint W s z ≤ p W * jointKL W s := by
  have ht {q : ℝ} (hq : 0 ≤ q) (a : ℝ) :
      q * a ≤ q * log q + exp a - q := by
    rcases hq.eq_or_lt with h | h
    · simpa [← h] using (exp_pos a).le
    have hu := log_tangent h (exp_pos a)
    rw [log_exp] at hu
    linarith only [hu]
  have hb := avg_mono fun x => avg_mono fun y => ht (joint_nonneg W s x y) (z x y)
  simp only [avg_sub, avg_add, joint_avg W s hp] at hb
  rw [endpoint_joint W s z hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  unfold jointKL
  linarith only [hb, hz]

theorem jointKL_nonneg (W : Host V) (s : Spine) (hp : 0 < p W) :
    0 ≤ jointKL W s := by
  have h := endpoint_le_KL W s hp (fun _ _ => 0) (by simp only [exp_zero, avg_const, le_refl])
  simp only [endpoint, chain_const, stat_const] at h
  exact le_of_mul_le_mul_left h hp

end
end Theta
