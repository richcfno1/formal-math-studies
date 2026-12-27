import Balance
import Comparison

/-! Rigidity under smoothing, and the reciprocal optimum at all densities. -/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

theorem square_rate (hr : Rate r) : 0 < 1-r^2 :=
  sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (show 2≠0 by decide))

theorem moment_order (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) : moment r g ≤ moment r h := by
  have he := mul_nonneg (mul_pos zero_lt_two (curve_pos hr n)).le
    (sub_nonneg.mpr (smooth_spread hs))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (he.trans (moment_stability hr hg hh hs)) (mul_pos (denominator hr hg) (square_rate hr)))

theorem mean_order (ha : Level r A) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) : mean r A g ≤ mean r A h := by
  have he := mul_nonneg (pow_pos (one_div_pos.mpr (base_pos ha)) 3).le
    (sub_nonneg.mpr (moment_order ha.1 hg hh hs))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (he.trans (mean_comparison ha hg hh hs)) (by exact_mod_cast length_pos hg))

theorem moment_rigid (hr : Rate r) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) : moment r g = moment r h ↔ Rotation g h := by
  constructor
  · intro hz
    have he := moment_stability hr hg hh hs
    rw [hz,sub_self,mul_zero] at he
    exact rigid_shift hs (le_antisymm (smooth_spread hs)
      (sub_nonpos.mp (nonpos_of_mul_nonpos_right he (mul_pos zero_lt_two (curve_pos hr n)))))
  · intro he
    exact le_antisymm (moment_order hr hg hh hs)
      (moment_order hr hh hg (rotation_smooth (rotation_symm he)))

theorem mean_rigid (ha : Level r A) (hg : Timing g n) (hh : Timing h n)
    (hs : Smoother g h) : mean r A g = mean r A h ↔ Rotation g h := by
  constructor
  · intro hz
    have he := mean_comparison ha hg hh hs
    rw [hz,sub_self,mul_zero] at he
    exact (moment_rigid ha.1 hg hh hs).mp (le_antisymm (moment_order ha.1 hg hh hs)
      (sub_nonpos.mp (nonpos_of_mul_nonpos_right he (pow_pos (one_div_pos.mpr (base_pos ha)) 3))))
  · intro he
    exact le_antisymm (mean_order ha hg hh hs)
      (mean_order ha hh hg (rotation_smooth (rotation_symm he)))

theorem reciprocal_delta (ha : Level r A) (hg : Timing g n) (hh : Timing h n) :
    reciprocal r A h 2-reciprocal r A g 2 = moment r h-moment r g := by
  rw [reciprocal_two ha hh,reciprocal_two ha hg]
  ring

theorem reciprocal_min_stability (ha : Level r A) (hg : Timing g n) :
    2*curve r n*uneven g n ≤
      (1-r^n)*(1-r^2)*(reciprocal r A g 2-reciprocal r A (mechanical m n) 2) := by
  have hh := mechanical_timing (timed_pos hg)
  rw [reciprocal_delta ha hh hg,mul_assoc (1-r^n),moment_delta ha.1 hh hg]
  linarith [even_stability ha.1 hg hh (mechanical_even m n)]

theorem reciprocal_minimum (ha : Level r A) (hg : Timing g n) :
    reciprocal r A (mechanical m n) 2 ≤ reciprocal r A g 2 ∧
    (reciprocal r A (mechanical m n) 2 = reciprocal r A g 2 ↔
      Rotation g (mechanical m n)) := by
  have h₀ := mul_pos (denominator ha.1 hg) (square_rate ha.1)
  have h₁ := mul_nonneg (mul_pos zero_lt_two (curve_pos ha.1 n)).le (uneven_nonneg g n)
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (h₁.trans (reciprocal_min_stability ha hg)) h₀),?_⟩
  have hh := mechanical_timing (timed_pos hg)
  rw [← balanced_iff hg,← even_iff ha.1 hg hh (mechanical_even m n)]
  have he := moment_delta ha.1 hh hg
  rw [← reciprocal_delta ha hh hg] at he
  constructor
  · intro hz
    rw [hz,sub_self,mul_zero] at he
    linarith
  · intro hz
    rw [hz,sub_self,mul_zero] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (square_rate ha.1).ne')).symm


end
end Season
