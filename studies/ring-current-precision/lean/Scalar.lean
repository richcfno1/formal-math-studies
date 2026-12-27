import Coordinates

/-! A supporting line with a rational remainder. -/
open Real Set
noncomputable section
namespace RingFlow

def span (k x : ℝ) := √(x^2+4*k)
def root (k x : ℝ) := (span k x - x)/2
def dual (k x : ℝ) := x*span k x + 2*k*force x (root k x)
def loss (x v w : ℝ) := 2*x*(v-w)^2/(x+v)

variable {k x v w y : ℝ}

theorem root_pos (hk : 0 < k) (hx : 0 < x) : 0 < root k x := by
  have h : x < span k x := by
    unfold span
    nth_rw 1 [← sqrt_sq hx.le]
    exact sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  unfold root
  linarith

theorem root_mul (hk : 0 < k) (x : ℝ) : root k x * (x+root k x) = k := by
  unfold root span
  linear_combination (sq_sqrt (show 0 ≤ x^2+4*k by positivity))/4

theorem root_cost (k x : ℝ) : cost x (root k x) = x*span k x := by
  unfold cost root
  ring

theorem separated (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    root k y < x + root k x := by
  by_contra! hn
  have hp := root_pos hk hx
  have hq := root_pos hk hy
  have he := mul_lt_mul_of_pos_left
    (show root k x < y+root k y by linarith) hq
  nlinarith [root_mul hk x,root_mul hk y,mul_le_mul_of_nonneg_left hn hp.le]

theorem root_mono (hx : 0 < x) {j : ℝ} (hk : 0 < k) (hj : k < j) :
    root k x < root j x := by
  unfold root span
  linarith [sqrt_lt_sqrt (show 0 ≤ x^2+4*k by positivity)
    (show x^2+4*k < x^2+4*j by linarith),hx]

theorem root_inverse (hx : 0 < x) (hv : 0 < v) : root (v*(x+v)) x = v := by
  unfold root span
  rw [show x^2+4*(v*(x+v)) = (x+2*v)^2 by ring,sqrt_sq (by positivity)]
  ring

theorem force_strict (hx : 0 < x) (hv : 0 < v) (h : v < w) : force x w < force x v := by
  have hw := hv.trans h
  apply log_lt_log (by positivity)
  rw [div_lt_div_iff₀ hw hv]
  nlinarith

theorem tangent (hx : 0 < x) (hv : 0 < v) (hw : 0 < w) :
    cost x w + loss x v w + 2*(w*(x+w))*(force x w-force x v) ≤ cost x v := by
  have h := log_le_sub_one_of_pos (show 0 < ((x+w)/w)/((x+v)/v) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  unfold force cost loss
  calc
    _ ≤ x*(x+2*w) + 2*x*(v-w)^2/(x+v) +
        2*(w*(x+w))*(((x+w)/w)/((x+v)/v)-1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _
    _ = _ := by field_simp;ring

theorem local_gap (hk : 0 < k) (hx : 0 < x) (hv : 0 < v) :
    dual k x + loss x v (root k x) ≤ cost x v + 2*k*force x v := by
  have h := tangent hx hv (root_pos hk hx)
  rw [root_mul hk,root_cost] at h
  unfold dual
  linarith only [h]

theorem loss_nn (hx : 0 < x) (hv : 0 < v) (w : ℝ) : 0 ≤ loss x v w := by
  unfold loss
  positivity

theorem loss_eq (hx : 0 < x) (hv : 0 < v) : loss x v w = 0 ↔ v = w := by
  unfold loss
  rw [div_eq_zero_iff]
  simp [hx.ne',(add_pos hx hv).ne',sub_eq_zero]
end RingFlow
