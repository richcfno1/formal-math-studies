import Kernel

noncomputable section
open Finset
namespace MomentPath

def poly (s t x : ℝ) := (t^2 - s^2) * sq x - (2*s*t*(t-s)) * |x| + s^2 * hinge t x

variable {s t x : ℝ} {p q : Law}

theorem poly_contact (hs : 0 ≤ s) (hst : s ≤ t) (h : x = 0 ∨ t ≤ |x|) :
    poly s t x = t^2 * hinge s x := by
  unfold poly hinge sq
  rcases h with e|e
  · subst x
    simp [max_eq_right (show -s ≤ 0 by linarith), max_eq_right (show -t ≤ 0 by linarith)]
  rw [max_eq_left (sub_nonneg.mpr e), max_eq_left (sub_nonneg.mpr (hst.trans e))]
  ring

theorem poly_bound (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    poly s t x ≤ t^2 * hinge s x := by
  by_cases h : t ≤ |x|
  · exact (poly_contact hs hst (Or.inr h)).le
  unfold poly hinge sq
  rw [max_eq_right (show |x|-t ≤ 0 by linarith)]
  rcases le_total s |x| with d|d
  · rw [max_eq_left (sub_nonneg.mpr d)]
    linarith [sq_nonneg (s*(t-|x|))]
  rw [max_eq_right (sub_nonpos.mpr d)]
  have l : (t+s)*|x| ≤ 2*s*t := by nlinarith
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) (abs_nonneg x)) (sub_nonneg.mpr l)]

theorem poly_expect (p : Law) (s t : ℝ) :
    p (poly s t) = (t^2 - s^2) * p sq - (2*s*t*(t-s)) * p abs + s^2 * p (hinge t) := by
  rw [← scale p _ sq, ← scale p _ abs, ← scale p _ (hinge t), ← minus, ← plus]
  rfl

theorem spread_contact (p : Law) (hs : 0 ≤ s) (hst : s ≤ t) (a : ℝ) :
    run p (spread t a) (poly s t) = t^2 * run p (spread t a) (hinge s) := by
  rw [← scale, run_eval, run_eval]
  congr 1
  funext x
  unfold spread
  split
  · have u : t ≤ |t| := le_abs_self _
    have v : t ≤ |-t| := by rwa [abs_neg]
    rw [branch_eval, branch_eval, poly_contact hs hst (Or.inr u),
      poly_contact hs hst (Or.inr v), poly_contact hs hst (Or.inl rfl)]
  rename_i d
  exact poly_contact hs hst (Or.inr (le_of_not_gt d))

theorem keep_high (p : Law) (ht : 0 < t) (h : t ≤ s) (a : ℝ) :
    run p (spread t a) (hinge s) = p (hinge s) := by
  rw [run_eval]
  simp_rw [spread_high h ht]

theorem minimal (hq : Dist q) (h : Dominates p q) (ht : 0 < t) (a : ℝ)
    (m : run p (spread t a) abs = q abs) (n : run p (spread t a) sq = q sq) :
    Dominates (run p (spread t a)) q := by
  intro s hs
  rcases le_total t s with e|e
  · rw [keep_high p ht e]
    exact h s hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [← spread_contact p hs e a]
  calc
    _ ≤ q (poly s t) := by
      rw [poly_expect, poly_expect, m, n, keep_high p ht le_rfl]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h t ht.le) (sq_nonneg _))
    _ ≤ _ := by rw [← scale]; exact hq.mono fun x _ => poly_bound hs e x

end MomentPath
