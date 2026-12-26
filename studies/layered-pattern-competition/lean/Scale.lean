import Finite

/-! Stability of the prefix growth law near zero reverse weight. -/
noncomputable section
namespace Layer

def s := Real.sqrt 3

theorem root_sq : s^2 = 3 := Real.sq_sqrt (by norm_num)

theorem root_lo : 17/10 ≤ s := by
  have h : 0 ≤ s := Real.sqrt_nonneg _
  nlinarith [root_sq]

theorem root_hi : s ≤ 7/4 := by nlinarith [root_sq]

def potential (t x a : ℝ) := (4*|a-s*x|+28*t)/(x+a)

variable {x y a b t : ℝ}

theorem factor_small (hx : 0 ≤ x) (ha : 0 ≤ a) :
    |(3-2*s)*a + (2-s)*x| ≤ (x+a)/2 := by
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right root_hi ha,
    mul_le_mul_of_nonneg_right root_hi hx,mul_le_mul_of_nonneg_right root_lo ha,
    mul_le_mul_of_nonneg_right root_lo hx]

theorem error_small (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : a ≤ b) (hy : 0 ≤ y)
    (hm : x+a+b+y=1) : |a^2 - 2*a*b + 2*y*(b-a)| ≤ 2*b := by
  have h := ha.trans hb
  have ha' : a ≤ 1 := by linarith
  have hy' : y ≤ 1 := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hy (sub_nonneg.mpr hb),mul_le_mul_of_nonneg_right ha' h]
  · nlinarith [mul_le_mul_of_nonneg_right hy' h,mul_nonneg hy ha,mul_le_mul_of_nonneg_left hb ha]

theorem split_identity (h : Pair t a b (2*(x+t*y))) :
    (b-s*(x+a))*(b+(s-2)*(x+a)) =
    -(a-s*x)*((3-2*s)*a+(2-s)*x) + t*(a^2 - 2*a*b + 2*y*(b-a)) := by
  linear_combination stationary_polynomial h - a^2 * root_sq

theorem acceleration (ht : 0 < t) (ht' : t ≤ 1/4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Pair t a b (2*(x+t*y))) :
    4*(x+a) ≤ 5*b := by
  have hb := ordered h (by linarith)
  have hh := gap_bound h (by linarith) ht
  have ha := h.pa
  have hc := mul_nonneg ht.le hy
  have hd := mul_nonneg (show 0 ≤ 2*(x+t*y) by linarith) (sub_nonneg.mpr hb)
  rw [← stationary_polynomial h] at hd
  have hr : 3*a ≤ 2*b := by
    apply le_of_mul_le_mul_right _ h.pb
    linarith [mul_nonneg ht.le (sq_nonneg a),
      mul_le_mul_of_nonneg_right ht' (mul_nonneg ha.le h.pb.le)]
  linarith [h.pb]

theorem contraction (ht : 0 < t) (ht' : t ≤ 1/4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x+a+b+y=1) (h : Pair t a b (2*(x+t*y))) :
    |b-s*(x+a)| *(x+a) ≤ |a-s*x| *(x+a) + 4*t*b := by
  have hb := ordered h (by linarith)
  have hp := add_pos_of_nonneg_of_pos hx h.pa
  have hl : (x+a)/2 ≤ b+(s-2)*(x+a) := by
    linarith [acceleration ht ht' hx hy h,mul_le_mul_of_nonneg_right root_lo hp.le]
  have hu := mul_le_mul_of_nonneg_left hl (abs_nonneg (b-s*(x+a)))
  have hz : 0 < b+(s-2)*(x+a) := by linarith
  rw [← abs_of_pos hz,← abs_mul,split_identity h] at hu
  apply le_trans (b := 2 * |-(a-s*x)*((3-2*s)*a+(2-s)*x) +
    t*(a^2 - 2*a*b + 2*y*(b-a))|) (by linarith only [hu])
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two)
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos ht]
  linarith only [mul_le_mul_of_nonneg_left (factor_small hx h.pa.le) (abs_nonneg (a-s*x)),
    mul_le_mul_of_nonneg_left (error_small hx h.pa.le hb hy hm) ht.le]

theorem log_estimate {p : ℝ} (hp : 0 < p) (hb : 0 < b) (hu : b ≤ 7*p) :
    |Real.log (p+b) - Real.log p - Real.log (1+s)| ≤ 3*|b-s*p| / (p+b) := by
  have hq := add_pos hp hb
  have hs : 0 < 1+s := by linarith [root_lo]
  have hr := mul_pos hp hs
  rw [sub_sub,← Real.log_mul hp.ne' hs.ne',abs_sub_le_iff]
  constructor
  · rw [← Real.log_div hq.ne' hr.ne']
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos hq hr))
    rw [div_sub_one hr.ne',div_le_div_iff₀ hr hq]
    have hv : p+b ≤ 3*(p*(1+s)) := by
      linarith [mul_le_mul_of_nonneg_left root_lo hp.le]
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (b-s*p)) hq.le,
      mul_le_mul_of_nonneg_left hv (abs_nonneg (b-s*p))]
  · rw [← Real.log_div hr.ne' hq.ne']
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos hr hq))
    rw [div_sub_one hq.ne']
    apply div_le_div_of_nonneg_right _ hq.le
    linarith [neg_le_abs (b-s*p),abs_nonneg (b-s*p)]

theorem step_potential (ht : 0 < t) (ht' : t ≤ 1/4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x+a+b+y=1) (h : Pair t a b (2*(x+t*y)))
    (h0 : t/2 ≤ x+a) :
    |Real.log (x+a+b) - Real.log (x+a) - Real.log (1+s)| + potential t (x+a) b ≤
    potential t x a := by
  have hp := add_pos_of_nonneg_of_pos hx h.pa
  have hu : b ≤ 7*(x+a) := by
    have h1 := h.pa
    have h2 := h.pb
    have hh := step_bound h (by linarith) ht.le
      (mul_nonneg zero_le_two (add_nonneg hx (mul_nonneg ht.le hy)))
    linarith [mul_le_of_le_one_right ht.le (show y ≤ 1 by linarith)]
  apply le_trans (add_le_add_left (log_estimate hp h.pb hu) _)
  unfold potential
  rw [← add_div,div_le_div_iff₀ (add_pos hp h.pb) hp]
  have h1 : 7*(x+a) ≤ 4*(x+a+b) := by linarith [acceleration ht ht' hx hy h]
  linarith only [contraction ht ht' hx hy hm h,
    mul_le_mul_of_nonneg_left h1 (abs_nonneg (a-s*x))]
end Layer
