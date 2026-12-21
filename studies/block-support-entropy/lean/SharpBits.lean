import ReadBits
import Numerical

namespace BlockBound

/-- Convert the additive entropy loss into a root bound. -/
theorem add_loss {L K U k : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ L)
    (hk' : K ≤ k * Real.log 2) (hu : K - k * beta ≤ U)
    (h : L ^ 2 ≤ (k+1) * ((L+k*Real.log 2)*K-L*(U-Real.log 2))) :
    L ^ 2 ≤ (k+1) * ((k * Real.log 2)^2 + L*(k*beta+Real.log 2)) := by
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hk' (mul_nonneg hk h2),
    mul_le_mul_of_nonneg_left hu hl]

theorem add_loss_param {L k a : ℝ} (hk : 0 ≤ k)
    (ha : 0 < a) (hb : beta ≤ a * Real.log 2)
    (h : L ^ 2 ≤ (k+1) * ((k * Real.log 2)^2 + L*(k*beta+Real.log 2))) :
    L ≤ (a*k*(k+1)+(k+1)+k/a)*Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra! big
  have pos : 0 < L := lt_trans (by positivity) big
  have base : a*k*(k+1)*Real.log 2 ≤ L := by
    apply le_trans _ big.le
    apply mul_le_mul_of_nonneg_right _ h2.le
    exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ k + 1))
      (le_add_of_nonneg_right (by positivity))
  have rest : (k+1) * (k * Real.log 2)^2 ≤ L * (k/a * Real.log 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right base (by positivity : 0 ≤ k/a * Real.log 2))
    apply le_of_eq
    field_simp
  have cmp := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ L * (k+1) * k by positivity)
  linarith only [h, cmp, rest, mul_lt_mul_of_pos_left big pos]

theorem add_loss_numeric {L k : ℝ} (hk : 0 ≤ k)
    (h : L ^ 2 ≤ (k+1) * ((k * Real.log 2)^2 + L*(k*beta+Real.log 2))) :
    L ≤ ((77/408)*k*(k+1)+63/10*k+1)*Real.log 2 := by
  apply (add_loss_param hk (by norm_num) beta_upper_exact h).trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith

end BlockBound
