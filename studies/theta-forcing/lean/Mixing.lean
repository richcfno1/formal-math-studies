import Information
import Hoeffding
import CutGain

/-! From the entropy estimate to a scale-free cut estimate. -/

namespace Theta
open Real
noncomputable section

variable {V : Type} [Fintype V]

/-- An endpoint-dependent observable. The starting point selects a test row. -/
def bias (W : Host V) (s : Spine) (t : V → V → ℝ) (x : V) :=
  chain W (len s) (fun y => t x y - avg (t x)) x

def testLog (W : Host V) (s : Spine) (t : V → V → ℝ) (x y : V) :=
  4 * bias W s t x * (t x y - avg (t x)) + (-(2 * bias W s t x ^ 2))

theorem testLog_mean (W : Host V) (s : Spine) (t : V → V → ℝ) :
    endpoint W s (testLog W s t) = 2 * normSq W (bias W s t) := by
  rw [endpoint, normSq, ← stat_mul]
  apply congrArg (stat W)
  funext x
  unfold testLog
  simp only [chain_add, chain_const, chain_mul]
  unfold bias
  ring

variable [Nonempty V]

theorem testLog_valid (W : Host V) (s : Spine) (t : V → V → ℝ)
    (ht : ∀ x y, 0 ≤ t x y ∧ t x y ≤ 1) :
    (avg fun x => avg fun y => exp (testLog W s t x y)) ≤ 1 := by
  refine le_trans ?_ (avg_const V 1).le
  apply avg_mono
  intro x
  have h := mgf_bound (t x) (ht x) (4 * bias W s t x)
  rw [show (4 * bias W s t x) ^ 2 / 8 = 2 * bias W s t x ^ 2 by ring] at h
  simp only [testLog, exp_add, avg_mul_right, exp_neg]
  exact (mul_inv_le_iff₀ (exp_pos _)).mpr (by simpa only [one_mul] using h)

/-- Conditional mixing and the stationary marginal are charged simultaneously.
Test sets may depend on the starting vertex. -/
theorem mixing_bound (W : Host V) (s : Spine) (m : ℕ) (hp : 0 < p W)
    (t : V → V → ℝ) (ht : ∀ x y, 0 ≤ t x y ∧ t x y ≤ 1) :
    (m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) * degKL W +
      2 * (m + 1 : ℝ) * (normSq W (bias W s t) / p W) ≤ logGap W s m := by
  have h := log_moment_test W s m hp _ (testLog_valid W s t ht)
  rw [testLog_mean, mul_div_assoc] at h
  linarith only [h]

theorem single_test (W : Host V) (s : Spine) (m : ℕ) (hp : 0 < p W)
    (t : V → ℝ) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1) :
    2 * (m + 1 : ℝ) * (normSq W (chain W (len s) (fun x => t x - avg t)) / p W) ≤
      logGap W s m := by
  have h := mixing_bound W s m hp (fun _ => t) (fun _ => ht)
  exact le_trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
    (degKL_nonneg W hp))) h

theorem cut_log (W : Host V) (s : Spine) (m : ℕ) (hp : 0 < p W)
    (a b : V → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    (m + 1 : ℝ) * (cut W a b / p W) ^ (2 * len s) ≤ 4 ^ len s * logGap W s m := by
  refine le_trans (mul_le_mul_of_nonneg_left (cut_gain W (len s) (len_pos s)
    hp a b ha hb) (by positivity)) ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [single_test W s m hp a ha, single_test W s m hp b hb]

/-- Any density which dominates the moment inherits the same forcing rate. -/
theorem transfer_log (W : Host V) (s : Spine) (m : ℕ) (hp : 0 < p W)
    (a b : V → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    (D : ℝ) (hD : moment W s (m+2) ≤ D) :
    (m + 1 : ℝ) * (cut W a b / p W) ^ (2 * len s) ≤
      4 ^ len s * log (D / (p W ^ size s) ^ (m+2)) := by
  refine (cut_log W s m hp a b ha hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact log_le_log (div_pos (moment_pos W s m hp) (by positivity))
    (div_le_div_of_nonneg_right hD (by positivity))

end
end Theta
