import Base

open MeasureTheory Filter
namespace Peak
open scoped Classical
noncomputable section

/-- Truncate an interval integral on the left or right at a strict cut. -/
theorem cut_right (f : ℝ → ℝ) {a b x : ℝ} (hab : a ≤ b) (hax : a ≤ x) :
    (∫ z in a..b, if z < x then f z else 0) = ∫ z in a..min b x, f z := by
  have hh : (fun z => if z < x then f z else 0) = (Set.Iio x).indicator f := by
    ext z
    simp [Set.indicator]
  rw [hh,intervalIntegral.integral_of_le hab,setIntegral_indicator measurableSet_Iio,
    intervalIntegral.integral_of_le (le_min hab hax)]
  apply setIntegral_congr_set
  rw [← Set.Ioc_inter_Iic]
  filter_upwards [Iio_ae_eq_Iic (a := x) (μ := volume)] with z hz
  exact and_congr Iff.rfl hz

theorem cut_left (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∫ z in (0:ℝ)..1, if x < z then f z else 0) = ∫ z in x..1, f z := by
  have hh : (fun z => if x < z then f z else 0) = (Set.Ioi x).indicator f := by
    ext z
    simp [Set.indicator]
  rw [hh,intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator measurableSet_Ioi,
    Set.Ioc_inter_Ioi,max_eq_right hx.1,intervalIntegral.integral_of_le hx.2]

end
end Peak
