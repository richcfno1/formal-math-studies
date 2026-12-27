import Minimum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Exact second-order constant for unrestricted slot probabilities. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}
open Real Filter Topology

theorem vanishing_step : Tendsto halfStep atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (π/2)
    simp only [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall (fun i => by unfold halfStep; field_simp))
  filter_upwards [eventually_gt_atTop 0] with i hi
  exact (half_bounds hi).1.ne'

theorem shifted_barrier (k : ℕ) :
    Tendsto (fun i : ℕ => ((i:ℝ)+k)^2 * (barrier i - 1/4)) atTop (𝓝 (π^2/16)) := by
  have h := tendsto_tan_div_nhdsNE_zero.comp vanishing_step
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((k:ℝ)-1)
  have h2 := ((h.mul (h1.const_add 1)).const_mul (π/4)).pow 2
  simp only [mul_zero, add_zero, mul_one, div_pow] at h2
  rw [show π^2/16 = π^2/4^2 by norm_num]
  apply h2.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hπ := pi_pos
  simp only [Function.comp_apply,barrier,level,halfStep]
  field_simp
  ring

theorem best_limit :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * (best m - 1/4)) atTop (𝓝 (π^2/16)) := by
  rw [← tendsto_add_atTop_iff_nat 8]
  have hl := (tendsto_add_atTop_iff_nat 8).mpr (shifted_barrier 0)
  have hu := shifted_barrier 8
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards with i
    simp only [Nat.cast_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (joint_barrier (by omega)) _)
      (sq_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (joint_upper hi) _) (sq_nonneg _)

theorem seed_sandwich (hm : 0 < m) :
    1/4 - 1/(4*((m:ℝ)+1)) ≤ m * (seedValue m - 1/4) ∧
      m * (seedValue m - 1/4) ≤ 1/4 := by
  let i := (m+1)/2
  have h0 : 2*(i:ℝ) ≤ m+1 := by exact_mod_cast (show 2*i ≤ m+1 by unfold i; omega)
  have h1 : (m:ℝ) ≤ 2*i := by exact_mod_cast (show m ≤ 2*i by unfold i; omega)
  have he : seedValue m = i * ((m:ℝ)+1-i) / (m*(m+1 : ℝ)) := by
    rw [seedValue,Nat.cast_sub (show (m+1)/2 ≤ m+1 by omega),Nat.cast_add_one]
  rw [he]
  constructor <;> field_simp <;> nlinarith [sq_nonneg ((m:ℝ)+1-2*i)]

theorem seed_limit :
    Tendsto (fun m : ℕ => m * (seedValue m - 1/4)) atTop (𝓝 (1/4 : ℝ)) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/4)
  have hx := ht.const_sub (1/4)
  simp only [mul_zero,sub_zero] at hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hx tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with i hi
    rw [show (1:ℝ)/4 * (1/(i+1 : ℝ)) = 1/(4*((i:ℝ)+1)) by field_simp]
    exact (seed_sandwich hi).1
  filter_upwards [eventually_gt_atTop 0] with i hi
  exact (seed_sandwich hi).2

end
end Trade
