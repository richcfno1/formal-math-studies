import Attainment
import Five
import Partition
import Rounding
import Size

/-! The exact Thiele and PAV welfare profiles, equality and sharpness.
Here we collect the fixed and bounded distance results and compare the
unrestricted optimum with the two leading powers of the committee size. -/

namespace Approval
open Finset
noncomputable section

variable {a : ℕ → ℝ} {r d k s : ℕ}

theorem thiele_profile (ha : Regular a) (r : ℕ) (hd : 0 < d) :
    IsGLB (ratios a r d) (profile a r d) ∧
    IsGLB (atMost a (d+r) d) (profile a r d) ∧
    (profile a r d < 1 → (profile a r d ∈ ratios a r d ↔
      ∀ s ≤ d+r, piece a r d s = profile a r d → RationalShare (a s))) :=
  ⟨exact_profile ha r hd, distance_exact ha hd r, attainment_iff ha hd⟩

theorem pav_profile (hd : 0 < d) (hs : s ≤ d+r) (hc : Crossing r d s) :
    IsLeast (ratios harm r d) ((top (d+r) s : ℝ) / base r d s) ∧
    IsLeast (atMost harm (d+r) d) ((top (d+r) s : ℝ) / base r d s) := by
  rw [← harmonic_piece hd, (minimizer_iff hd hs).mpr hc]
  exact ⟨harmonic_exact r hd, pav_distance hd r⟩

theorem pav_remainder (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) (hu2 : u^2 = k) :
    2 / u - 2 / k < profile harm 0 k ∧ profile harm 0 k ≤ 2 / u - 1 / k := by
  obtain ⟨s,hs,he⟩ := profile_attained harm 0 k
  obtain ⟨ha,hb⟩ := (unrestricted_contact hk hs).mp he
  have h1 : (s : ℝ)^2 ≤ k := by exact_mod_cast (show s^2 ≤ k by nlinarith)
  have h2 : (k : ℝ) ≤ (s + 2 : ℝ)^2 := by exact_mod_cast (show k ≤ (s+2)^2 by nlinarith)
  have hl : (s : ℝ) ≤ u := by nlinarith
  have hr : u ≤ s + 2 := by nlinarith
  have hp : 0 < u := by nlinarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk]
  have h3 : ((s : ℝ) + 1 - u)^2 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst s
      have he1 : k = 1 := by omega
      rw [he1, Nat.cast_one] at hu2
      have : u = 1 := by nlinarith
      norm_num [this]
    nlinarith [show (1 : ℝ) ≤ s by exact_mod_cast h]
  have h4 : (k : ℝ) * profile harm 0 k =
      2*u - 2 + (((s : ℝ) + 1 - u)^2 + 1) / (s+1 : ℝ) := by
    rw [← he,harmonic_piece hk]
    simp [top,base]
    field_simp
    nlinarith
  have h5 : ((k : ℝ) * (2 / u)) = 2*u := by rw [← hu2]; field_simp
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp' : (0 : ℝ) < ((s : ℝ) + 1 - u)^2 + 1 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ hk'.le
    rw [mul_sub,h5,mul_div_cancel₀ _ hk'.ne',h4]
    exact lt_add_of_pos_right _ (div_pos hp' (by positivity))
  apply le_of_mul_le_mul_left _ hk'
  rw [mul_sub,h5,mul_div_cancel₀ _ hk'.ne',h4]
  have hx : (((s : ℝ) + 1 - u)^2 + 1) / (s+1 : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < s+1)]
    linarith
  linarith

theorem five_seats : IsLeast (atMost harm 5 5) (3/5) := by
  convert pav_value (s := 2) (k := 5) (by decide) (by decide) (by decide) using 1
  norm_num

end
end Approval
