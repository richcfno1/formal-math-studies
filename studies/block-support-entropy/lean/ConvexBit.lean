import BitDefs
import Mathlib.Analysis.Convex.Deriv

/-! # Convexity of the binary entropy gap -/

namespace BlockBound

theorem beta_pos : 0 < beta := by
  unfold beta
  exact sub_pos.mpr (Real.binEntropy_lt_log_two.mpr (by norm_num))

/-- On the open interval the logarithms of the input probability cancel. -/
theorem gap_derivative {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun t => Real.binEntropy (t * y) - y * Real.binEntropy t)
      (y * (Real.log ((1 - x * y) / (1 - x)) - Real.log y)) x := by
  have hp : 0 < x * y := mul_pos hx.1 hy.1
  have hlt : x * y < 1 := (mul_le_of_le_one_right hx.1.le hy.2).trans_lt hx.2
  have hleft := (Real.differentiableAt_binEntropy hp.ne' hlt.ne).hasDerivAt.comp x
    ((hasDerivAt_id' x).mul_const y)
  have hright := (Real.differentiableAt_binEntropy hx.1.ne' hx.2.ne).hasDerivAt.const_mul y
  convert hleft.sub hright using 1
  · rfl
  rw [Real.deriv_binEntropy, Real.deriv_binEntropy,
    Real.log_div (sub_pos.mpr hlt).ne' (sub_pos.mpr hx.2).ne',
    Real.log_mul hx.1.ne' hy.1.ne']
  ring

theorem convex_gap {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x => Real.binEntropy (x * y) - y * Real.binEntropy x) := by
  rcases hy.1.eq_or_lt with he | hp
  · subst y
    simp only [mul_zero, Real.binEntropy_zero, zero_mul, sub_zero]
    exact convexOn_const (0 : ℝ) (convex_Icc _ _)
  have hy' : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp, hy.2⟩
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact ((Real.binEntropy_continuous.comp (continuous_id'.mul_const y)).sub
      (Real.binEntropy_continuous.const_mul y)).continuousOn
  · rw [interior_Icc]
    exact fun _ hx => (gap_derivative hx hy').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx z hz h
    rw [(gap_derivative hx hy').deriv, (gap_derivative hz hy').deriv]
    apply mul_le_mul_of_nonneg_left _ hp.le
    refine sub_le_sub ?_ le_rfl
    have hlt : x * y < 1 := (mul_le_of_le_one_right hx.1.le hy.2).trans_lt hx.2
    apply Real.log_le_log (div_pos (sub_pos.mpr hlt) (sub_pos.mpr hx.2))
    rw [div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hz.2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy.2)]

end BlockBound
