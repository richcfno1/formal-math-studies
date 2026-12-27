import Realization
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Even with real-valued marginals the exact infimum uses ordinary
unweighted voters. A flat marginal may force a smaller contact index. -/

namespace Approval
open Finset
noncomputable section
variable {a : ℕ → ℝ} {r d s : ℕ} {q : ℝ}

theorem slope_between {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ (b t : ℕ) (z : ℝ), 0 < b ∧ (t : ℝ) = b * z ∧ x < z ∧ z < y := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1 / (y-x))
  have hg : 0 < y-x := sub_pos.mpr h
  have hb' : (0 : ℝ) < b := (div_pos zero_lt_one hg).trans hb
  have hm := (div_lt_iff₀ hg).mp hb
  let t := ⌊(b : ℝ) * x⌋₊ + 1
  refine ⟨b,t,(t : ℝ) / b, Nat.cast_pos.mp hb', (mul_div_cancel₀ _ hb'.ne').symm, ?_, ?_⟩
  · rw [lt_div_iff₀ hb', mul_comm]
    simpa [t] using Nat.lt_floor_add_one ((b : ℝ) * x)
  · rw [div_lt_iff₀ hb', show (t : ℝ) = _ from Nat.cast_add_one _]
    linarith [Nat.floor_le (mul_nonneg hb'.le hx)]

theorem strict_contact (ha : Regular a) (hd : 0 < d)
    (hq : profile a r d < q) (h1 : q ≤ 1) :
    ∃ s ≤ d + r, num r d s (a s) < q * den r d s (a s) ∧ a s < a (s-1) := by
  classical
  have hh : ¬q ≤ profile a r d := not_le.mpr hq
  rw [admissible ha hd] at hh
  push Not at hh
  let s := Nat.find hh
  obtain ⟨hs,hc⟩ := Nat.find_spec hh
  refine ⟨s, hs, hc, ?_⟩
  by_contra! h
  have he : a (s-1) = a s := le_antisymm h (ha.2.2 (Nat.sub_le _ _))
  have hne : s ≠ 0 := by
    intro he0
    change num r d s (a s) < q * den r d s (a s) at hc
    rw [he0] at hc
    have := mul_le_of_le_one_left (den_pos hd r 0 (ha.2.1 0)).le h1
    simp only [num, den, ha.1, Nat.cast_zero, Nat.min_zero, sub_zero,
      one_mul, zero_add, add_zero] at hc this
    exact (not_lt.mpr this) hc
  have hlim : s - 1 < Nat.find hh := Nat.sub_lt (Nat.pos_of_ne_zero hne) one_pos
  have hb : q * den r d (s-1) (a s) ≤ num r d (s-1) (a s) := by
    rw [← he]
    exact le_of_not_gt (fun ht => Nat.find_min hh hlim ⟨by omega, ht⟩)
  have hq0 := (profile_pos ha hd r).trans hq
  have hmin : ((min r s : ℕ) : ℝ) ≤ ((min r (s-1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show min r s ≤ min r (s-1) + 1 by omega)
  have hA := sub_nonneg.mpr (ha.le_one s)
  have hmul := mul_le_mul_of_nonneg_left hmin (mul_nonneg hq0.le hA)
  change num r d s (a s) < q * den r d s (a s) at hc
  have hcast : ((s-1 : ℕ) : ℝ) = s - (1 : ℝ) := by
    rw [Nat.cast_sub (Nat.pos_of_ne_zero hne), Nat.cast_one]
  unfold den num at hb hc
  rw [hcast] at hb
  linarith only [hb, hc, hmul, mul_nonneg (sub_nonneg.mpr h1) hA]

theorem beat_bound (ha : Regular a) (hd : 0 < d) (hq : profile a r d < q) :
    ∃ v ∈ ratios a r d, v < q := by
  by_cases h1 : q ≤ 1
  · obtain ⟨s, hs, hc, hdrop⟩ := strict_contact ha hd hq h1
    let gap := q * den r d s (a s) - num r d s (a s)
    let k := (d + r : ℝ)
    have hk : 0 < k := by unfold k; positivity
    have hg : 0 < gap := sub_pos.mpr hc
    obtain ⟨b,t,x,hb,hm,hx,hx'⟩ := slope_between (ha.2.1 s)
      (lt_min hdrop (lt_add_of_pos_right _ (div_pos hg hk)))
    obtain ⟨hhi,hclose⟩ := lt_min_iff.mp hx'
    refine ⟨_, realize ha hd hs hb hm hx.le hhi.le, ?_⟩
    rw [div_lt_iff₀ (den_pos hd _ _ ((ha.2.1 _).trans hx.le))]
    have hstep := (lt_div_iff₀ hk).mp (sub_lt_iff_lt_add'.mpr hclose)
    have hq0 := (profile_pos ha hd r).trans hq
    have hs0 := mul_nonneg (sub_nonneg.mpr hx.le) (Nat.cast_nonneg (α := ℝ) s)
    have hmin : ((min r s : ℕ) : ℝ) ≤ r := Nat.cast_le.mpr (min_le_left _ _)
    have hden := mul_nonneg hq0.le (mul_nonneg (sub_nonneg.mpr hx.le)
      (sub_nonneg.mpr hmin))
    unfold gap k num den at hstep
    unfold num den
    linarith only [hstep, hs0, hden]
  · have h : piece a r d 0 = 1 := by
      rw [piece, div_eq_iff (den_pos hd _ _ (ha.2.1 _)).ne']
      simp [num, den, ha.1]
    have hm : ((1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) * a 0 := by simp [ha.1]
    exact ⟨_, piece_attained ha hd (Nat.zero_le _) (by decide : 0 < 1) hm,
      h.trans_lt (lt_of_not_ge h1)⟩

/-- Exact guarantee of every normalized nonincreasing real Thiele sequence. -/
theorem exact_profile (ha : Regular a) (r : ℕ) (hd : 0 < d) :
    IsGLB (ratios a r d) (profile a r d) := by
  refine ⟨fun _ hv => ratios_bound ha hd hv, ?_⟩
  intro q h
  by_contra! hq
  obtain ⟨v,hv,hlt⟩ := beat_bound ha hd hq
  exact (not_lt.mpr (h hv)) hlt

end
end Approval
