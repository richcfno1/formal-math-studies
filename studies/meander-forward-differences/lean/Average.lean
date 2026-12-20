import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Real MeasureTheory
noncomputable section
namespace Zhao

def V (x : ℝ) := cos x ^ 2
def mean (f : ℝ → ℝ) := (2/π) * ∫ x in (0:ℝ)..π/2, f (V x)

variable {f g : ℝ → ℝ}

theorem rangeV (x : ℝ) : 0 ≤ V x ∧ V x ≤ 1 := by
  rw [V]
  exact ⟨sq_nonneg _,by nlinarith [sin_sq_add_cos_sq x,sq_nonneg (sin x)]⟩

theorem mean_congr (h : ∀ v, f v = g v) : mean f = mean g := congrArg _ (funext h)

theorem mean_const (c : ℝ) : mean (fun _ => c) = c := by
  rw [mean,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  field_simp

theorem mean_mul (c : ℝ) (f : ℝ → ℝ) : mean (fun v => c * f v) = c * mean f := by
  rw [mean,mean,intervalIntegral.integral_const_mul]
  ring

theorem mean_add (hf : Continuous f) (hg : Continuous g) :
    mean (fun v => f v + g v) = mean f + mean g := by
  unfold mean V
  rw [intervalIntegral.integral_add,mul_add]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem mean_sub (hf : Continuous f) (hg : Continuous g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  unfold mean V
  rw [intervalIntegral.integral_sub,mul_sub]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem mean_mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v, 0 ≤ v → v ≤ 1 → f v ≤ g v) : mean f ≤ mean g := by
  unfold mean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by positivity)
  · apply Continuous.intervalIntegrable; unfold V; fun_prop
  · apply Continuous.intervalIntegrable; unfold V; fun_prop
  exact fun x _ => h _ (rangeV x).1 (rangeV x).2

def moment (m : ℕ) := mean (fun v => v^m)
def ratio (x : ℝ) := (2*x+1)/(2*x+2)

theorem moment_zero : moment 0 = 1 := by simp [moment,mean_const]

theorem moment_next (m : ℕ) : moment (m+1) = ratio m * moment m := by
  simp only [moment,mean,V,← pow_mul,mul_add,mul_one]
  rw [integral_cos_pow]
  simp [ratio,cos_pi_div_two,sin_zero]
  ring

theorem moment_bound (m : ℕ) : 1 ≤ (2*(m:ℝ)+1) * moment m := by
  induction m with
  | zero => simp [moment_zero]
  | succ m ih =>
    rw [moment_next]
    push_cast
    apply le_trans ih
    have hm : 0 < moment m := pos_of_mul_pos_right (by linarith : 0 < (2*(m:ℝ)+1)*moment m)
      (by positivity)
    rw [ratio, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hm.le
    field_simp
    linarith

theorem moment_pos (m : ℕ) : 0 < moment m :=
  pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (moment_bound m)) (by positivity)

end Zhao
