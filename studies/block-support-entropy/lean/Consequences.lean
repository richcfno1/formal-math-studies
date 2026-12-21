import BlockDefs

namespace BlockBound

/-- A lower bound for the output support entropy gives an explicit bound on the
row entropy. The parameter is the allowed fractional loss of support entropy. -/
theorem quadratic_param {L K U k a : ℝ} (ha : 0 < a) (_ha' : a ≤ 1)
    (hK : 0 ≤ K) (hK' : K ≤ k * Real.log 2) (hU : (1 - a) * K ≤ U)
    (h : L ^ 2 ≤ (k + 1) * ((L + k * Real.log 2) * K - L * (U - Real.log 2))) :
    L ≤ (a * k * (k + 1) + (k + 1) + k / a) * Real.log 2 := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 ≤ k := le_of_mul_le_mul_right (by rw [zero_mul]; exact hK.trans hK') hc
  have hk' : 0 ≤ k + 1 := add_nonneg hk zero_le_one
  have hka : 0 ≤ k / a := div_nonneg hk ha.le
  -- Compare the row entropy in bits with the leading term.
  rcases le_or_gt (L / Real.log 2) (a * k * (k + 1)) with hlo | hhi
  · apply (div_le_iff₀ hc).mp
    exact hlo.trans ((le_add_of_nonneg_right hk').trans (le_add_of_nonneg_right hka))
  have hlarge := (lt_div_iff₀ hc).mp hhi
  have hL : 0 < L :=
    lt_of_le_of_lt (mul_nonneg (mul_nonneg (mul_nonneg ha.le hk) hk') hc.le) hlarge
  have hinner : (L + k * Real.log 2) * K - L * (U - Real.log 2) ≤
      (a * L + k * Real.log 2) * (k * Real.log 2) + L * Real.log 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hU hL.le
    have h₂ := mul_le_mul_of_nonneg_left hK'
      (add_nonneg (mul_nonneg ha.le hL.le) (mul_nonneg hk hc.le))
    linarith only [h₁, h₂]
  apply le_of_mul_le_mul_right _ hL
  calc
    L * L = L ^ 2 := (pow_two L).symm
    _ ≤ (k + 1) * ((a * L + k * Real.log 2) * (k * Real.log 2) + L * Real.log 2) :=
      h.trans (mul_le_mul_of_nonneg_left hinner hk')
    _ = (a * k * (k + 1) + (k + 1)) * Real.log 2 * L +
        (k / a * Real.log 2) * (a * k * (k + 1) * Real.log 2) := by
      field_simp
      ring
    _ ≤ (a * k * (k + 1) + (k + 1)) * Real.log 2 * L + (k / a * Real.log 2) * L :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlarge.le (mul_nonneg hka hc.le))
    _ = _ := by ring

/-- In particular, retaining half the support entropy suffices for the
quadratic bound with leading coefficient one half. -/
theorem quadratic_half {L K U k : ℝ}
    (hK : 0 ≤ K) (hK' : K ≤ k * Real.log 2) (hU : K / 2 ≤ U)
    (h : L ^ 2 ≤ (k + 1) * ((L + k * Real.log 2) * K - L * (U - Real.log 2))) :
    L ≤ (k * (k + 1) / 2 + 3 * k + 1) * Real.log 2 := by
  refine (quadratic_param (a := 1/2) (by norm_num) (by norm_num) hK hK'
    (by linarith only [hU]) h).trans_eq ?_
  ring

end BlockBound
