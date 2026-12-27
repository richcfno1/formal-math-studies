import Extremes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic scale of the finite maximum

Rounding up the trial width `n / log n` loses at most a linear term
on the log scale. The reverse estimate uses the tangent bound for the
logarithm twice and applies at every positive integer width.
-/

open Finset
noncomputable section
namespace Shearer

def centre (n : ℕ) : ℝ := n * (Real.log n - Real.log (Real.log n))

theorem log_envelope {n : ℕ} (hn : 32 ≤ n) :
    centre n - 2 * (n : ℝ) ≤ Real.log (envelope n) ∧ Real.log (envelope n) ≤ centre n := by
  have hn' : (2 : ℝ)^2 ≤ n := by norm_num; exact_mod_cast (show 4 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn'
  have hlog : 1 ≤ Real.log n := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hn')
    rw [Real.log_pow]
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hlog0 : 0 < Real.log n := zero_lt_one.trans_le hlog
  unfold centre
  constructor
  · let s := ⌈(n : ℝ) / Real.log n⌉₊
    have ht := div_pos hn0 hlog0
    have hs : s ≤ n := Nat.ceil_le.mpr (div_le_self hn0.le hlog)
    have hs0 : (0 : ℝ) < s := ht.trans_le (Nat.le_ceil _)
    refine le_trans ?_ (Real.log_le_log (pow_pos hs0 _) (envelope_at hs))
    rw [Real.log_pow, Nat.cast_sub hs]
    have ha := Real.log_le_log ht (Nat.le_ceil _)
    rw [Real.log_div hn0.ne' hlog0.ne'] at ha
    have hb := Real.log_le_log hs0 (Nat.cast_le.mpr hs)
    have hc := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ht.le).le hlog0.le
    rw [add_mul, div_mul_cancel₀ _ hlog0.ne'] at hc
    linarith only [mul_le_mul_of_nonneg_left ha hn0.le, mul_le_mul_of_nonneg_left hb hs0.le,
      hc, Real.log_le_sub_one_of_pos hn0]
  · obtain ⟨s, hs, he⟩ := exists_mem_eq_sup' (show (range (n+1)).Nonempty by simp)
      (fun j : ℕ => (j : ℝ)^(n-j))
    change envelope n = (s : ℝ)^(n-s) at he
    have hs0 : (0 : ℝ) < s := by
      by_contra! h
      have hz : (s : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      have hp := envelope_pos n
      have hs' : s = 0 := by exact_mod_cast hz
      rw [he, hz, zero_pow (show n - s ≠ 0 by omega)] at hp
      exact zero_lt_one.not_ge hp
    rw [he, Real.log_pow, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hs))]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos (mul_pos hs0 hlog0) hn0)
    have h₂ := Real.log_le_sub_one_of_pos (div_pos hn0 hs0)
    rw [Real.log_div (mul_pos hs0 hlog0).ne' hn0.ne', Real.log_mul hs0.ne' hlog0.ne'] at h₁
    rw [Real.log_div hn0.ne' hs0.ne'] at h₂
    have ha := mul_le_mul_of_nonneg_left h₁ hn0.le
    have hb := mul_le_mul_of_nonneg_left h₂ hs0.le
    rw [mul_sub _ _ 1, mul_div_cancel₀ _ hn0.ne'] at ha
    rw [mul_sub _ _ 1, mul_div_cancel₀ _ hs0.ne'] at hb
    linarith only [ha, hb, hs0]

end Shearer
