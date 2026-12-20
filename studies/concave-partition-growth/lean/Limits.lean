import Closure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace ConeCount
open Finset


open Real Filter
open scoped Topology

def error (n : ℕ) := 3*log (growth n) - log n - 2*log (sizeLog n)

theorem bounded_error {n : ℕ} (h : 16 ≤ n) :
    -log (2^41) ≤ error n ∧ error n ≤ log (19^3) := by
  have hn : 0 < n := by omega
  have a := (positive h).2
  have t := size_pos n
  have u := log_le_log (by positivity) (lower h)
  have v := log_le_log (by positivity) (upper h)
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_pow (growth n)] at u
  rw [log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow (sizeLog n)] at v
  push_cast at u v
  unfold error
  constructor <;> linarith

theorem log_limit : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem size_limit : Tendsto sizeLog atTop atTop :=
  tendsto_atTop_add_const_left _ _ log_limit

theorem negligible {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun n => error n / f n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.const_div_atTop (-log (2^41))) (h.const_div_atTop (log (19^3))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 16,h.eventually (eventually_ge_atTop 0)] with n hn t
    exact div_le_div_of_nonneg_right (bounded_error hn).1 t
  filter_upwards [eventually_ge_atTop 16,h.eventually (eventually_ge_atTop 0)] with n hn t
  exact div_le_div_of_nonneg_right (bounded_error hn).2 t

theorem log_correction :
    Tendsto (fun n : ℕ => (log (growth n) - log n/3) / log (sizeLog n))
      atTop (𝓝 (2/3)) := by
  have g : Tendsto (fun n => log (sizeLog n)) atTop atTop := tendsto_log_atTop.comp size_limit
  have v := ((negligible g).add_const 2).div_const 3
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with n hn
  unfold error
  field_simp
  ring

theorem small_term :
    Tendsto (fun n : ℕ => log (sizeLog n) / log n) atTop (𝓝 0) := by
  have w : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
  have u := (w.comp size_limit).mul ((log_limit.const_div_atTop 1).add_const 1)
  rw [zero_mul] at u
  apply u.congr'
  filter_upwards [log_limit.eventually (eventually_gt_atTop 0)] with n h
  have a := size_pos n
  simp only [Function.comp_apply]
  field_simp
  unfold sizeLog
  ring

theorem weak_exponent :
    Tendsto (fun n : ℕ => log (growth n) / log n) atTop (𝓝 (1/3)) := by
  have u := (((negligible log_limit).add (small_term.const_mul 2)).add_const 1).div_const 3
  rw [mul_zero,zero_add,zero_add] at u
  apply u.congr'
  filter_upwards [log_limit.eventually (eventually_gt_atTop 0)] with n h
  unfold error
  field_simp
  ring

theorem divergence :
    Tendsto (fun n : ℕ => growth n / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  have h : Tendsto (fun n => sizeLog n ^ (2/3:ℝ) / 16384) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) ((tendsto_rpow_atTop (by norm_num)).comp size_limit)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 16] with n hn
  have a := (positive hn).2
  have w := size_pos n
  have t : 0 < n := by omega
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [div_pow,div_pow,← rpow_mul_natCast w.le,← rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  rw [show (2/3:ℝ)*(↑(3:ℕ)) = ↑(2:ℕ) by norm_num,
    show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num,rpow_one,rpow_natCast]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [lower hn,pow_pos a 3]

end ConeCount
