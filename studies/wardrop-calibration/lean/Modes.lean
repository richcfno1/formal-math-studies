import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A supporting inequality for each latency mode

For degree d and an effective multiplier x, the scalar problem is
to minimize t^(d+1) + x(1-t) on the nonnegative half-line. Degree
zero represents a constant latency and requires x ≤ 1.
-/

noncomputable section
namespace Wardrop
variable {d : ℕ} {x y p q a b : ℝ}

def line (d : ℕ) (x t : ℝ) := t^(d+1) + x*(1-t)

def touch (d : ℕ) (x : ℝ) : ℝ :=
  if d = 0 then 0 else (x / (d+1:ℝ)) ^ (1/(d:ℝ))

def dual (d : ℕ) (x : ℝ) := line d x (touch d x)

theorem touch_zero (d : ℕ) : touch d 0 = 0 := by
  unfold touch
  split
  · rfl
  rename_i hd
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  simp only [zero_div,Real.zero_rpow (show (1/(d:ℝ)) ≠ 0 by positivity)]

theorem touch_const (x : ℝ) : touch 0 x = 0 := by simp [touch]

theorem dual_const (x : ℝ) : dual 0 x = x := by simp [dual,touch_const,line]

theorem touch_nonneg (d : ℕ) (hx : 0 ≤ x) : 0 ≤ touch d x := by
  unfold touch
  split <;> positivity

theorem touch_eq (hd : 0 < d) (hx : 0 ≤ x) :
    ((d:ℝ)+1)*touch d x ^ d = x := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  simp only [touch,hd.ne',↓reduceIte]
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hp.ne', Real.rpow_one]
  exact mul_div_cancel₀ _ (by positivity)

theorem touch_cont (d : ℕ) : Continuous (touch d) := by
  unfold touch
  by_cases hd : d = 0
  · simp only [hd,↓reduceIte]
    exact continuous_const
  simp only [hd,↓reduceIte]
  exact (continuous_id.div_const _).rpow_const fun _ => Or.inr (by positivity)

theorem dual_cont (d : ℕ) : Continuous (dual d) :=
  ((touch_cont d).pow _).add (continuous_id.mul (continuous_const.sub (touch_cont d)))

def defect (d : ℕ) (t z : ℝ) :=
  t^(d+1)-z^(d+1)-((d:ℝ)+1)*z^d*(t-z)

theorem defect_step (d : ℕ) (x y : ℝ) :
    defect (d+1) x y = y*defect d x y + (x-y)*(x^(d+1)-y^(d+1)) := by
  unfold defect
  push_cast
  ring

theorem defect_nonneg (d : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ defect d x y := by
  induction d with
  | zero => simp [defect]
  | succ d ih =>
    rw [defect_step]
    refine add_nonneg (mul_nonneg hy ih) ?_
    rcases le_total x y with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))

theorem defect_pos (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    0 < defect d x y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [defect_step]
  refine add_pos_of_nonneg_of_pos (mul_nonneg hy (defect_nonneg k hx hy)) ?_
  rcases hne.lt_or_gt with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
      (sub_neg.mpr (pow_lt_pow_left₀ h hx (Nat.succ_ne_zero _)))
  exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (pow_lt_pow_left₀ h hy (Nat.succ_ne_zero _)))

theorem line_gap (hd : 0 < d) (hx : 0 ≤ x) (y : ℝ) :
    line d x y - dual d x = defect d y (touch d x) := by
  unfold dual line defect
  rw [touch_eq hd hx]
  ring

theorem dual_le (hx : 0 ≤ x) (hd : d = 0 → x ≤ 1) (hy : 0 ≤ y) :
    dual d x ≤ line d x y := by
  rcases Nat.eq_zero_or_pos d with rfl|hl
  · rw [dual_const,line,pow_one]
    linarith only [mul_nonneg hy (sub_nonneg.mpr (hd rfl))]
  exact sub_nonneg.mp ((line_gap hl hx y).symm ▸ defect_nonneg d hy (touch_nonneg d hx))

theorem dual_lt (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : y ≠ touch d x) :
    dual d x < line d x y := by
  rw [← sub_pos,line_gap hd hx]
  exact defect_pos hd hy (touch_nonneg d hx) hne

theorem dual_positive (hx : 0 < x) (h : touch d x ≤ 1) : 0 < dual d x := by
  unfold dual line
  rcases h.eq_or_lt with he|hl
  · rw [he]
    simp
  exact add_pos_of_nonneg_of_pos (pow_nonneg (touch_nonneg _ hx.le) _)
    (mul_pos hx (sub_pos.mpr hl))

end Wardrop
