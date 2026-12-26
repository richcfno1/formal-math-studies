import Surplus
import WalkLaws

/-! An exponential test for the endpoint law, with the scale chosen
from the moment itself. All dual powers below are integer powers. -/

namespace Theta
open Real
noncomputable section

variable {V : Type} [Fintype V]

theorem moment_lower [Nonempty V] (W : Host V) (s : Spine) (m : ℕ) :
    (p W ^ size s) ^ (m+2) ≤ moment W s (m+2) := by
  have h := surplus_lower W s m
  exact sub_nonneg.mp (le_trans
    (mul_nonneg (pow_nonneg (pow_nonneg (p_lo W) _) _) (fluct_nonneg W s)) h)

theorem young_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    (m+2 : ℝ) * (x * y ^ (m+1)) ≤ x ^ (m+2) + (m+1 : ℝ) * y ^ (m+2) := by
  have h := quadratic_tangent hx hy m
  rw [pow_add y m 2] at h ⊢
  rw [pow_succ y m]
  linarith only [h, mul_nonneg (pow_nonneg hy m) (sq_nonneg (x-y))]

/-- Duality at the r-th root of the moment. -/
theorem moment_holder (W : Host V) (s : Spine) (m : ℕ) (h : V → V → ℝ)
    (hh : ∀ x y, 0 ≤ h x y) (hu : (avg fun x => avg fun y => h x y ^ (m+2)) ≤ 1)
    (τ : ℝ) (hτ : 0 < τ) (ht : moment W s (m+2) = τ ^ (m+2)) :
    (avg fun x => avg fun y => kernel W s x y * h x y ^ (m+1)) ≤ τ := by
  have he := avg_mono fun x => avg_mono fun y =>
    young_nat (kernel_lo W s x y) (mul_nonneg hτ.le (hh x y)) m
  simp only [mul_pow, mul_left_comm (kernel W s _ _) (τ ^ (m+1)), avg_mul, avg_add] at he
  unfold moment at ht
  rw [ht] at he
  have e := mul_le_of_le_one_right (pow_nonneg hτ.le (m+2)) hu
  apply le_of_mul_le_mul_left _ (show 0 < (m + 2 : ℝ) * τ ^ (m+1) by positivity)
  rw [pow_succ τ (m+1)] at e he
  linarith only [he, mul_le_mul_of_nonneg_left e (show 0 ≤ (m + 1 : ℝ) by positivity)]

def baseTest (m : ℕ) (z : ℝ) := exp (z / (m + 2 : ℝ))

theorem baseTest_pow (m : ℕ) (z : ℝ) :
    baseTest m z ^ (m + 2) = exp z := by
  rw [baseTest, ← exp_natCast_mul, Nat.cast_add, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]

theorem baseTest_log (m : ℕ) (z : ℝ) :
    log (baseTest m z) = z / (m + 2 : ℝ) := log_exp _

def dualTest (b τ : ℝ) (m : ℕ) (z : ℝ) := b / τ * (baseTest m z) ^ (m+1)

theorem dualTest_pos {b τ : ℝ} (hb : 0 < b) (ht : 0 < τ) (m : ℕ) (z : ℝ) :
    0 < dualTest b τ m z := by unfold dualTest baseTest; positivity

theorem dualTest_log {b τ : ℝ} (hb : 0 < b) (ht : 0 < τ) (m : ℕ) (z : ℝ) :
    log (dualTest b τ m z) =
      (log b - log τ) + ((m+1 : ℝ) / (m+2 : ℝ)) * z := by
  have h : 0 < baseTest m z := exp_pos _
  rw [dualTest, log_mul (div_pos hb ht).ne' (pow_pos h _).ne', log_div hb.ne' ht.ne',
    log_pow, baseTest_log, Nat.cast_add, Nat.cast_one]
  ring

theorem dualTest_avg (W : Host V) (s : Spine) (m : ℕ)
    (z : V → V → ℝ) (hz : (avg fun x => avg fun y => exp (z x y)) ≤ 1)
    (τ : ℝ) (hτ : 0 < τ) (ht : moment W s (m+2) = τ ^ (m+2)) (b : ℝ) (hb : 0 ≤ b) :
    (avg fun x => avg fun y => kernel W s x y * dualTest b τ m (z x y)) ≤ b := by
  have h := moment_holder W s m (fun x y => baseTest m (z x y))
    (fun x y => (exp_pos _).le) (by simpa only [baseTest_pow] using hz) τ hτ ht
  simp only [dualTest, mul_left_comm (kernel W s _ _) (b / τ), avg_mul]
  exact (mul_le_mul_of_nonneg_left h (div_nonneg hb hτ.le)).trans_eq
    (div_mul_cancel₀ _ hτ.ne')

def endpoint (W : Host V) (s : Spine) (z : V → V → ℝ) :=
  stat W fun x => chain W (len s) (z x) x

theorem dualTest_endpoint (W : Host V) (s : Spine) (m : ℕ) (z : V → V → ℝ)
    {b τ : ℝ} (hb : 0 < b) (ht : 0 < τ) :
    endpoint W s (fun x y => log (dualTest b τ m (z x y))) =
      p W * (log b - log τ) + ((m+1 : ℝ) / (m+2 : ℝ)) * endpoint W s z := by
  simp only [endpoint, dualTest_log hb ht, chain_add, chain_const, chain_mul,
    stat_add, stat_const, stat_mul]

end
end Theta
