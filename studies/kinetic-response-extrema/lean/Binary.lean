import BinaryShift
import Mathlib.Tactic.Linarith

/-! Realizing both ordered binary divergences exactly by one pair. -/

noncomputable section
namespace Kinetic

def binary (p q : ℝ) :=
  p * Real.log (p / q) + (1-p) * Real.log ((1-p)/(1-q))

theorem binaryShift_log {T x a b : ℝ} (hT : 0 < T) (hx : 0 < x)
    (ha : a = binaryShift T x) (hb : b = a + T) : Real.log (b / a) = x := by
  have h : 0 < a := ha.symm ▸ binaryShift_pos hT hx
  have he : a * (Real.exp x - 1) = T := by
    rw [ha, binaryShift, div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne']
  have hr : b / a = Real.exp x := (div_eq_iff h.ne').mpr (by linarith only [hb,he])
  rw [hr, Real.log_exp]

theorem binary_realization {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < 1 ∧ binary p q = A ∧ binary q p = B := by
  have ht := add_pos ha hb
  obtain ⟨x,y,hx,hy,he,hf⟩ := binaryShift_pair ha hb ht
  have hX := hb.trans hx
  have hY := ha.trans hy
  have hs := add_pos hX hY
  let p := (y-A) / (x+y)
  let q := (y+B) / (x+y)
  have h₁ : Real.log (q / p) = x := by
    unfold p q
    rw [div_div_div_cancel_right₀ hs.ne']
    exact binaryShift_log ht hX he (by ring)
  have h₂ : Real.log ((1-p)/(1-q)) = y := by
    unfold p q
    rw [one_sub_div hs.ne', one_sub_div hs.ne', div_div_div_cancel_right₀ hs.ne',
      show x + y - (y + B) = x - B by ring]
    exact binaryShift_log ht hY hf (by ring)
  refine ⟨p, q, div_pos (sub_pos.mpr hy) hs,
    div_lt_div_of_pos_right (by linarith only [ha,hb]) hs,
    (div_lt_one hs).mpr (by linarith only [hx]), ?_, ?_⟩
  · have heq : p * (x+y) = y-A := div_mul_cancel₀ _ hs.ne'
    rw [binary, ← inv_div q p, Real.log_inv, h₁, h₂]
    linarith only [heq]
  · have heq : q * (x+y) = y+B := div_mul_cancel₀ _ hs.ne'
    rw [binary, h₁, ← inv_div (1-p) (1-q), Real.log_inv, h₂]
    linarith only [heq]

end Kinetic
