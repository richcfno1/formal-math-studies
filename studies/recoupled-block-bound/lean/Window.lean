import Means

/-! # Exact certificates used in the final rate comparison (bits) -/

namespace BlockBound

set_option exponentiation.threshold 20000 in
theorem deficit_ceiling :
    (3:ℝ) / 4 * Real.log 3 / Real.log 2 - 1 < 0.1887219 := by
  have h : (3:ℕ)^12276 < 2^19457 := by decide
  have cmp (m n : ℕ) (hlt : (3:ℕ)^m < 2^n) :
      (m:ℝ) * Real.log 3 < n * Real.log 2 := by
    have hr : (3:ℝ)^m < 2^n := by exact_mod_cast hlt
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) hr
  have ha := cmp 12276 19457 h
  norm_num at ha
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [sub_lt_iff_lt_add,div_lt_iff₀ p]
  linarith

/-- A threshold is placed after a coordinate of exception probability r
with this probability. -/
noncomputable def survival (r : ℝ) : ℝ := min 1 (0.064 / (18*r+0.0114))

theorem low_piece {r : ℝ} (hr : 0 ≤ r) : survival r * (18*r+0.0114) ≤ 0.064 := by
  have h : 0 < 18*r+0.0114 := by linarith
  exact (le_div_iff₀ h).mp (min_le_right _ _)

theorem high_piece {r : ℝ} (hr : 0 ≤ r) :
    (1-survival r) * 0.189 + survival r * (18*r+0.0114) ≤ 0.0114 + 25*r := by
  have h : 0 < 18*r+0.0114 := by linarith
  unfold survival
  rcases le_total 1 (0.064 / (18*r+0.0114)) with ht|ht
  · rw [min_eq_left ht]
    linarith
  rw [min_eq_right ht,div_mul_cancel₀ _ h.ne']
  field_simp
  nlinarith only [sq_nonneg (900*r - 4.0638)]

/-- Under the independent-sampling bound a hypothetical large rate
forces a narrow range of average innovation and a small information gap. -/
theorem gap_window {c e s : ℝ} (hc : 0.04714999 ≤ c) (he : e ≤ 1) (hs : 0 ≤ s)
    (hind : c ≤ (1-e) * (0.1887219*e-s)) :
    0.487 < e ∧ e < 0.513 ∧ s < 0.000061 := by
  have hb : 0.04714999 ≤ (1-e)*(0.1887219*e) :=
    (hc.trans hind).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hs) (by linarith))
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    nlinarith only [hb,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 0.513-e by linarith)]
  · by_contra! h
    nlinarith only [hb,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ e-0.487 by linarith)]
  by_contra! h
  have hb' := mul_le_mul_of_nonneg_left (sub_le_sub_left h (0.1887219*e))
    (sub_nonneg.mpr he)
  nlinarith only [hc,hind,hb',sq_nonneg (2*0.1887219*e - (0.1887219+0.000061))]

/-- The two fractions use the same denominator as e and s. They
may sum to less than one when we include the constant column. -/
theorem gap_certificate {c e s low high : ℝ} (he : e ≤ 1) (hs : 0 ≤ s)
    (hind : c ≤ (1-e) * (0.1887219*e-s))
    (hl : low ≤ 1-e+2*s/0.0056) (hh : high * (23/24) ≤ e)
    (hpair : c ≤ (1-e)*(816*s+0.064023*low+0.0114*high)) : c < 0.04714999 := by
  by_contra! hc
  obtain ⟨he1,he2,hs'⟩ := gap_window hc he hs hind
  rw [show (0.0056:ℝ) = 56/10000 by norm_num, div_div_eq_mul_div] at hl
  have l : low ≤ 0.535 := by linarith only [hl,he1,hs']
  have g : high ≤ 0.536 := by linarith only [hh,he2]
  have b : 816*s+0.064023*low+0.0114*high ≤ 0.09014 := by linarith
  have w := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr he)
  linarith

end BlockBound
