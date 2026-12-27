import Fixed

/-! A quantitative supporting line for log(factor b (exp t)).
The proof decomposes the gap into two scalar log inequalities.
-/
open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}
variable {x y g : ℝ}

def remLog (x : ℝ) := x - 1 - Real.log x

theorem remLog_nonneg (hx : 0 < x) : 0 ≤ remLog x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

theorem root_remainder (hx : 0 < x) : (Real.sqrt x - 1)^2 ≤ remLog x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hx)
  rw [Real.log_sqrt hx.le] at h
  unfold remLog
  linarith only [h, Real.sq_sqrt hx.le]

theorem log_quadratic (hx : 0 < x) (hy : 0 < y) (hX : x ≤ V) (hY : y ≤ V) :
    (x-y)^2 ≤ 4*V^2*remLog (y/x) := by
  have ht := div_pos hy hx
  have hm : x * (y/x) = y := mul_div_cancel₀ _ hx.ne'
  have hr := Real.sq_sqrt ht.le
  have h1 : 0 ≤ x*(Real.sqrt (y/x)+1) := by positivity
  have h2 : x*(Real.sqrt (y/x)+1) ≤ 2*V := by
    have h : 2 * Real.sqrt (y/x) ≤ y/x + 1 := by
      linarith only [sq_nonneg (Real.sqrt (y/x)-1),hr]
    linarith only [mul_le_mul_of_nonneg_left h hx.le, hX,hY,hm]
  have he : x - y = x*(Real.sqrt (y/x)+1)*(1-Real.sqrt (y/x)) := by
    linear_combination x*hr + hm
  rw [he,mul_pow,sub_sq_comm 1]
  have h3 : (x*(Real.sqrt (y/x)+1))^2 ≤ 4*V^2 := by
    have h := pow_le_pow_left₀ h1 h2 2
    linarith only [h]
  exact mul_le_mul h3 (root_remainder ht) (sq_nonneg _) (by positivity)

theorem factor_cap (hb : Mix b) {x : ℝ} (hx : 1 < x) : factor b x ≤ x := by
  have h := mul_nonneg (sub_nonneg.mpr hb.2.le) (sub_nonneg.mpr hx.le)
  unfold factor
  linarith only [h]

def tangentGap (b x g : ℝ) :=
  factor b g * (Real.log (factor b x) - Real.log (factor b g)) -
    b*g*(Real.log x - Real.log g)

theorem split_gap (hb : Mix b) (hx : 1 < x) (hg : 1 < g) :
    tangentGap b x g = (1-b)*remLog (factor b g / factor b x) +
      b*g*remLog ((x/g)*(factor b g / factor b x)) := by
  have hP := zero_lt_one.trans (factor_gt hb hx)
  have hQ := zero_lt_one.trans (factor_gt hb hg)
  have hx' := zero_lt_one.trans hx
  have hg' := zero_lt_one.trans hg
  unfold tangentGap remLog
  rw [Real.log_mul (div_pos hx' hg').ne' (div_pos hQ hP).ne',
    Real.log_div hQ.ne' hP.ne',Real.log_div hx'.ne' hg'.ne']
  have hc : (1-b)*(factor b g / factor b x) + b*g*((x/g)*(factor b g / factor b x)) =
      factor b g := by
    field_simp
    unfold factor
    ring
  unfold factor at hc ⊢
  linear_combination -hc

theorem gap_quadratic (hb : Mix b) (hx : 1 < x) (hg : 1 < g) (hX : x ≤ V) (hG : g ≤ V) :
    (1-b)*b^2*(x-g)^2 ≤ 4*V^2*tangentGap b x g := by
  have hP := zero_lt_one.trans (factor_gt hb hx)
  have hQ := zero_lt_one.trans (factor_gt hb hg)
  have h := log_quadratic hP hQ ((factor_cap hb hx).trans hX) ((factor_cap hb hg).trans hG)
  rw [show factor b x - factor b g = b*(x-g) by unfold factor; ring, mul_pow] at h
  have hu := remLog_nonneg (mul_pos (div_pos (zero_lt_one.trans hx) (zero_lt_one.trans hg))
    (div_pos hQ hP))
  rw [split_gap hb hx hg]
  have hl := mul_nonneg (mul_pos hb.1 (zero_lt_one.trans hg)).le hu
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb.2.le),
    mul_nonneg (sq_nonneg V) hl]

end Menu
