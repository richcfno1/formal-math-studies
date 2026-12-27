import Gate

noncomputable section
open Finset
namespace MomentPath

def branch (t w x : ℝ) : Law :=
  ((w + x)/(2*t)) • point t + ((w - x)/(2*t)) • point (-t) + ((t-w)/t) • point 0

def spread (t a : ℝ) : Kernel := fun x =>
  if |x| < t then branch t (|x| + a * room t x) x else point x

variable {t w x a s b : ℝ} {p : Law}

theorem branch_eval (t w x : ℝ) (f : ℝ → ℝ) :
    branch t w x f = (w+x)/(2*t) * f t + (w-x)/(2*t) * f (-t) + (t-w)/t * f 0 := by
  simp [branch, point]

theorem branch_valid (ht : 0 < t) (h1 : t ≤ 1) (hl : |x| ≤ w) (hu : w ≤ t) :
    Dist (branch t w x) ∧ branch t w x id = x := by
  refine ⟨⟨?_, fun f hf => ?_, ⟨{t,-t,0},?_⟩⟩, ?_⟩
  · rw [branch_eval]
    field_simp
    ring
  · have r : |t| ≤ 1 := by rwa [abs_of_pos ht]
    have m : |-t| ≤ 1 := by rwa [abs_neg]
    rw [branch_eval]
    have e := abs_le.mp hl
    exact add_nonneg (add_nonneg
      (mul_nonneg (div_nonneg (by linarith) (by positivity)) (hf t r))
      (mul_nonneg (div_nonneg (by linarith) (by positivity)) (hf (-t) m)))
      (mul_nonneg (div_nonneg (by linarith) ht.le) (hf 0 (by norm_num)))
  · intro f g e
    simp only [branch_eval, e t (by simp), e (-t) (by simp), e 0 (by simp)]
  rw [branch_eval]
  simp only [id_eq]
  field_simp
  ring

theorem spread_valid (ht : 0 < t) (h1 : t ≤ 1) (ha : 0 ≤ a) (hb : a ≤ 1) :
    Valid (spread t a) := by
  intro x hx
  unfold spread
  split
  · rename_i d
    have e : room t x = t - |x| := max_eq_left (by linarith)
    rw [e]
    exact branch_valid ht h1 (by nlinarith) (by nlinarith)
  exact ⟨point_dist hx,rfl⟩

theorem spread_abs (ht : 0 < t) (a x : ℝ) :
    spread t a x abs = |x| + a * room t x := by
  unfold spread
  split
  · rw [branch_eval, abs_neg, abs_of_pos ht, abs_zero]
    field_simp
    ring
  rename_i d
  simp [point, room, max_eq_right (show t - |x| ≤ 0 by linarith)]

theorem spread_sq (ht : 0 < t) (a x : ℝ) :
    spread t a x sq = liftCost t x + t * (a * room t x) := by
  unfold spread
  split
  · rename_i d
    rw [branch_eval, liftCost, max_eq_left d.le]
    simp only [sq, abs_neg, abs_of_pos ht, abs_zero]
    field_simp
    ring
  rename_i d
  simp [point, sq, room, liftCost, max_eq_right (le_of_not_gt d),
    max_eq_right (show t - |x| ≤ 0 by linarith), pow_two]

theorem spread_high (h : t ≤ s) (ht : 0 < t) (a x : ℝ) :
    spread t a x (hinge s) = hinge s x := by
  unfold spread
  split
  · rename_i d
    rw [branch_eval]
    simp [hinge, abs_of_pos ht, max_eq_right (sub_nonpos.mpr h),
      max_eq_right (show |x|-s ≤ 0 by linarith), max_eq_right (show -s ≤ 0 by linarith)]
  rfl

theorem spread_moments (ht : 0 < t) (e : a * p (room t) = b - p abs) :
    run p (spread t a) abs = b ∧ run p (spread t a) sq = cost p (b - p abs) t := by
  rw [run_eval, run_eval]
  simp_rw [spread_abs ht, spread_sq ht]
  rw [plus p abs (fun x => a * room t x), scale, plus p (liftCost t) (fun x => t * (a * room t x)),
    scale, scale, e, cost]
  exact ⟨by ring, rfl⟩

end MomentPath
