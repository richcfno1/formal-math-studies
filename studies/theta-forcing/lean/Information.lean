import Dual
import Tilt

/-! Quantitative tree gluing by entropy and exponential duality. -/

namespace Theta
open Real
noncomputable section

variable {V : Type} [Fintype V]

def degKL (W : Host V) :=
  (stat W (fun x => log (deg W x)) - p W * log (p W)) / p W

/-- The raw gap is logarithmic and relative to the random benchmark. -/
def logGap (W : Host V) (s : Spine) (m : ℕ) :=
  log (moment W s (m+2) / (p W ^ size s) ^ (m+2))

variable [Nonempty V]

theorem degKL_nonneg (W : Host V) (hp : 0 < p W) : 0 ≤ degKL W := by
  apply div_nonneg _ hp.le
  have hv : 0 ≤ variance W := energy_nonneg _
  unfold stat
  linarith only [degree_entropy_gap W hp, hv]

theorem moment_pos (W : Host V) (s : Spine) (m : ℕ) (hp : 0 < p W) :
    0 < moment W s (m+2) := lt_of_lt_of_le (by positivity) (moment_lower W s m)

/-- Optimize the scale in the tilted tree estimate before choosing a test. -/
theorem log_moment_test (W : Host V) (s : Spine) (m : ℕ) (hp : 0 < p W)
    (z : V → V → ℝ) (hz : (avg fun x => avg fun y => exp (z x y)) ≤ 1) :
    (m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) * degKL W +
      (m + 1 : ℝ) * (endpoint W s z / p W) ≤ logGap W s m := by
  let b := p W ^ size s
  let τ := baseTest m (log (moment W s (m+2)))
  have hb : 0 < b := pow_pos hp _
  have ht : 0 < τ := exp_pos _
  have he : moment W s (m+2) = τ ^ (m+2) := by
    dsimp only [τ]
    rw [baseTest_pow, exp_log (moment_pos W s m hp)]
  have h := (tilt_entropy W s (fun x y => dualTest b τ m (z x y))
    (fun x y => dualTest_pos hb ht m _) hp).trans
    (mul_le_mul_of_nonneg_left (dualTest_avg W s m z hz τ ht he b hb.le) hp.le)
  rw [mul_comm (p W) b] at h
  have hh := le_of_mul_le_mul_left h hb
  change p W + ((size s - 1 : ℕ) : ℝ) * _ +
    endpoint W s (fun x y => log (dualTest b τ m (z x y))) ≤ p W at hh
  rw [dualTest_endpoint W s m z hb ht] at hh
  have hs := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ m + 2 by positivity)
  have hd : ((m : ℝ) + 2) * (((m : ℝ) + 1) / (m + 2 : ℝ)) = m+1 :=
    mul_div_cancel₀ _ (by positivity)
  simp only [mul_add ((m : ℝ) + 2), ← mul_assoc ((m : ℝ) + 2)
    (((m : ℝ) + 1) / (m + 2 : ℝ)), hd] at hs
  change _ ≤ log (moment W s (m+2) / b ^ (m+2))
  rw [he, log_div (pow_pos ht _).ne' (pow_pos hb _).ne', log_pow, log_pow,
    Nat.cast_add, Nat.cast_ofNat, degKL, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_le_iff₀ hp]
  linarith only [hs]

end
end Theta
