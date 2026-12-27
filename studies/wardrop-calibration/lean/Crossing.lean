import Rigidity

/-!
# Robust calibration for an uncertain increment

A gain t adds a multiple of the power latency. The implemented
multiple lies in [l*t,u*t]. Write H(x) for the degree-d dual
function. The minimax untruncated gain solves H(1+l*t)=H(1+u*t).
-/

noncomputable section
namespace Wardrop
variable {d : ℕ} {h l u t c p β : ℝ}

theorem touch_lt (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (hl : x < d+1) :
    touch d x < 1 := by
  by_contra! h
  have h' := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := d) h)
    (show 0 ≤ (d:ℝ)+1 by positivity)
  rw [touch_eq hd hx,mul_one] at h'
  exact hl.not_ge h'

theorem touch_gt (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (hu : (d:ℝ)+1 < x) :
    1 < touch d x := by
  by_contra! h
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (touch_nonneg d hx) h d)
    (show 0 ≤ (d:ℝ)+1 by positivity)
  rw [touch_eq hd hx,one_pow,mul_one] at h'
  exact hu.not_ge h'

theorem ideal (hd : 0 < d) : dual d (d+1) = 1 := by
  have he : touch d (d+1) = 1 := by
    have h : (d:ℝ)+1 ≠ 0 := by positivity
    simp [touch, hd.ne',h]
  simp [dual,he,line]

theorem away_ideal (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ d+1) : dual d x < 1 := by
  have h : (1:ℝ) ≠ touch d x := by
    intro h
    have he := touch_eq hd hx
    rw [← h,one_pow,mul_one] at he
    exact hne he.symm
  simpa [line] using dual_lt hd hx zero_le_one h

theorem dual_up (hd : 0 < d) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < d+1) :
    dual d x < dual d y := by
  have h := touch_lt hd (hx.trans hxy.le) hy
  have hl := dual_le hx (d := d) (fun he => (hd.ne' he).elim)
    (touch_nonneg d (hx.trans hxy.le))
  apply hl.trans_lt
  exact add_lt_add_right (mul_lt_mul_of_pos_right hxy (sub_pos.mpr h)) _

theorem dual_down (hd : 0 < d) {x y : ℝ} (hx : (d:ℝ)+1 < x) (hxy : x < y) :
    dual d y < dual d x := by
  have hp : 0 ≤ x := le_trans (by positivity) hx.le
  have h := touch_gt hd hp hx
  have hl := dual_le (hp.trans hxy.le) (d := d) (fun he => (hd.ne' he).elim) (touch_nonneg d hp)
  apply hl.trans_lt
  exact add_lt_add_right (mul_lt_mul_of_neg_right hxy (sub_neg.mpr h)) _

def Cross (d : ℕ) (l u c : ℝ) : Prop :=
  0 < c ∧ 1+l*c < d+1 ∧ (d:ℝ)+1 < 1+u*c ∧ dual d (1+l*c) = dual d (1+u*c)

theorem cross_exists (hd : 0 < d) (hl : 0 < l) (hu : l < u) : ∃ c, Cross d l u c := by
  have hv := hl.trans hu
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  let a := (d:ℝ)/u
  let b := (d:ℝ)/l
  have hab : a < b := div_lt_div_of_pos_left hp hl hu
  have ha : 0 < a := div_pos hp hv
  have hb := ha.trans hab
  have h₁ : 1+u*a = (d:ℝ)+1 := by rw [add_comm,show u*a = d from mul_div_cancel₀ _ hv.ne']
  have h₂ : 1+l*b = (d:ℝ)+1 := by rw [add_comm,show l*b = d from mul_div_cancel₀ _ hl.ne']
  have h₃ : dual d (1+l*a) < dual d (1+u*a) := by
    rw [h₁,ideal hd]
    exact away_ideal hd (by positivity) (by linarith only [h₁,mul_lt_mul_of_pos_right hu ha])
  have h₄ : dual d (1+u*b) < dual d (1+l*b) := by
    rw [h₂,ideal hd]
    exact away_ideal hd (by positivity) (by linarith only [h₂,mul_lt_mul_of_pos_right hu hb])
  have hc (z : ℝ) : Continuous (fun t => dual d (1+z*t)) :=
    (dual_cont _).comp (continuous_const.add (continuous_const.mul continuous_id))
  obtain ⟨c,hc',he⟩ := isPreconnected_Icc.intermediate_value₂
    (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    (hc l).continuousOn (hc u).continuousOn h₃.le h₄.le
  have hlo := hc'.1.lt_of_ne (by rintro rfl; exact h₃.ne he)
  have hhi := hc'.2.lt_of_ne (by rintro rfl; exact h₄.ne he.symm)
  exact ⟨c,ha.trans hlo,by linarith only [h₂,mul_lt_mul_of_pos_left hhi hl],
    by linarith only [h₁,mul_lt_mul_of_pos_left hlo hv],he⟩

end Wardrop
