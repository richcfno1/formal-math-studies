import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock

theorem mean_angle (x y : ℝ) :
    -(π / 2) ≤ (arcsin x + arcsin y) / 2 ∧
    (arcsin x + arcsin y) / 2 ≤ π / 2 := by
  obtain ⟨hx,hx'⟩ := arcsin_mem_Icc x
  obtain ⟨hy,hy'⟩ := arcsin_mem_Icc y
  constructor <;> linarith

theorem half_cos (x y : ℝ) : 0 ≤ cos ((arcsin y - arcsin x) / 2) := by
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · linarith [arcsin_le_pi_div_two x, neg_pi_div_two_le_arcsin y]
  · linarith [arcsin_le_pi_div_two y, neg_pi_div_two_le_arcsin x]

theorem arc_gain {x y : ℝ} (hx : -1 ≤ x) (hy : y ≤ 1) (h : x ≤ y) :
    y - x ≤ arcsin y - arcsin x := by
  have hg := abs_sin_sub_sin_le (arcsin y) (arcsin x)
  rw [sin_arcsin (hx.trans h) hy, sin_arcsin hx (h.trans hy),
    abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (arcsin_le_arcsin h))] at hg
  exact hg

theorem average_strict {x y : ℝ} (hx : -1 ≤ x) (hy : y ≤ 1)
    (h : x < y) (hp : 0 < x + y) :
    arcsin ((x + y) / 2) + arcsin ((x + y) / 2) < arcsin x + arcsin y := by
  have h1 := arcsin_lt_arcsin hx h hy
  have h2 := arcsin_lt_arcsin (x := -x) (y := y) (by linarith) (by linarith) hy
  rw [arcsin_neg] at h2
  have h3 : 0 < sin ((arcsin y + arcsin x) / 2) := by
    apply sin_pos_of_pos_of_lt_pi
    · linarith
    · linarith [(mean_angle y x).2, pi_pos]
  have h4 := cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := (arcsin y - arcsin x)/2)
    le_rfl (by linarith [arcsin_le_pi_div_two y, neg_pi_div_two_le_arcsin x, pi_pos])
    (by linarith)
  rw [cos_zero] at h4
  have hh := sin_add_sin (arcsin y) (arcsin x)
  rw [sin_arcsin (by linarith) hy, sin_arcsin hx (by linarith)] at hh
  have he : (x + y) / 2 < sin ((arcsin y + arcsin x) / 2) := by
    nlinarith [mul_lt_mul_of_pos_left h4 h3]
  have hv := arcsin_lt_iff_lt_sin (x := (x+y)/2) (by constructor <;> linarith)
    (mean_angle y x)
  linarith [hv.mpr he]

theorem spread_weak {l x y : ℝ} (hl : -1 ≤ l) (hx : l < x) (h : x ≤ y)
    (hn : x + y ≤ 0) :
    arcsin l + arcsin (x + y - l) ≤ arcsin x + arcsin y := by
  let z := x + y - l
  have hz : y < z := by unfold z; linarith
  have hz' : z ≤ 1 := by unfold z; linarith
  have h1 := arcsin_lt_arcsin hl hx (by linarith)
  have h2 := arcsin_lt_arcsin (by linarith) hz hz'
  have h3 := arcsin_le_arcsin h
  have h4 := arcsin_le_arcsin (show y ≤ -x by linarith)
  rw [arcsin_neg] at h4
  have he := cos_lt_cos_of_nonneg_of_le_pi (x := (arcsin y - arcsin x)/2)
    (y := (arcsin z - arcsin l)/2) (by linarith)
    (by linarith [arcsin_le_pi_div_two z, neg_pi_div_two_le_arcsin l, pi_pos]) (by linarith)
  have hf : sin ((arcsin y + arcsin x)/2) ≤ 0 := by
    have ha := sin_le_sin_of_le_of_le_pi_div_two (mean_angle y x).1
      (show 0 ≤ π / 2 by linarith [pi_pos]) (by linarith)
    simpa only [sin_zero] using ha
  change arcsin l + arcsin z ≤ _
  by_contra! ht
  have hg := sin_lt_sin_of_lt_of_le_pi_div_two (mean_angle y x).1
    (mean_angle z l).2 (by linarith)
  have ha := sin_add_sin (arcsin y) (arcsin x)
  have hb := sin_add_sin (arcsin z) (arcsin l)
  rw [sin_arcsin (by linarith) (by linarith), sin_arcsin (by linarith) (by linarith)] at ha
  rw [sin_arcsin (by linarith) hz', sin_arcsin hl (by linarith)] at hb
  rcases hf.eq_or_lt with heq|hneg
  · rw [heq, mul_zero, zero_mul] at ha
    have hz0 : z = -l := by unfold z; linarith
    rw [hz0, arcsin_neg] at ht
    rw [show y = -x by linarith, arcsin_neg] at ht
    linarith
  · have hs := mul_lt_mul_of_neg_left he hneg
    have hu := mul_le_mul_of_nonneg_right hg.le (half_cos l z)
    have hz0 : z + l = y + x := by unfold z; ring
    linarith only [ha,hb,hs,hu,hz0]

end PhaseLock
