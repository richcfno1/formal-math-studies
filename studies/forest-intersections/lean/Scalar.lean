import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Scalar estimates for the entropy of a rooted forest -/

noncomputable section

namespace ForestMeet

def massLog (x : ℝ) : ℝ := x * Real.log x

def toll (x : ℝ) : ℝ := massLog x - massLog (x - 1)

/-- Moving both endpoints of a unit secant to the right increases its slope. -/
theorem toll_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : toll a ≤ toll b := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  have hc : ConvexOn ℝ (Set.Ici 0) massLog := Real.convexOn_mul_log
  have h₁ : a - 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have h₂ : b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have u := hc.secant_mono_aux2 h₁ h₂ (by linarith : a - 1 < a) h
  have v := hc.secant_mono_aux3 h₁ h₂ (by linarith : a - 1 < b - 1) (by linarith)
  simpa only [sub_sub_cancel, div_one, toll] using u.trans v

theorem toll_nonneg {a : ℝ} (ha : 2 ≤ a) : 0 ≤ toll a := by
  refine le_trans ?_ (toll_mono le_rfl ha)
  have h : (2 : ℝ) - 1 = 1 := by norm_num
  simpa only [toll, massLog, h, Real.log_one, mul_zero, sub_zero] using
    Real.mul_log_nonneg (x := 2) (by norm_num)

/-- A secant of length at least one lies below the final unit secant. -/
theorem loss {s m M : ℝ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hm : m ≤ M) :
    massLog m - massLog s ≤ (m - s) * toll M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (toll_mono (by linarith : 2 ≤ m) hm)
    (by linarith : 0 ≤ m - s))
  rcases (show s ≤ m - 1 by linarith).eq_or_lt with rfl | h
  · simp only [sub_sub_cancel, one_mul, toll, le_refl]
  have hc : ConvexOn ℝ (Set.Ici 0) massLog := Real.convexOn_mul_log
  have u := hc.secant_mono_aux3 (Set.mem_Ici.mpr (by linarith : 0 ≤ s))
    (Set.mem_Ici.mpr (by linarith : 0 ≤ m)) h (by linarith)
  rw [sub_sub_cancel, div_one, div_le_iff₀ (by linarith : 0 < m - s)] at u
  rwa [mul_comm (m - s), toll]

/-- The tangent bound for the logarithm, with a positive weight. -/
theorem log_tangent {w x t : ℝ} (hw : 0 < w) (hx : 0 < x) (ht : 0 < t) :
    w * (Real.log x - Real.log w - Real.log t) ≤ x / t - w := by
  have u := Real.log_le_sub_one_of_pos (show 0 < x / w / t by positivity)
  rw [Real.log_div (div_pos hx hw).ne' ht.ne', Real.log_div hx.ne' hw.ne'] at u
  refine (mul_le_mul_of_nonneg_left u hw.le).trans_eq ?_
  field_simp

/-- Combine two positive contributions at weights `M - 1` and `1`. -/
theorem pack {M x y : ℝ} (hM : 2 ≤ M) (hx : 0 < x) (hy : 0 < y) :
    (M - 1) * Real.log x + Real.log y + toll M ≤ M * Real.log (x + y) := by
  have h : 0 < M := by linarith
  have ht : 0 < (x + y) / M := by positivity
  have u := log_tangent (by linarith : 0 < M - 1) hx ht
  have v := log_tangent zero_lt_one hy ht
  have w : x / ((x + y) / M) + y / ((x + y) / M) = M := by
    rw [← add_div]
    field_simp
  rw [Real.log_div (add_pos hx hy).ne' h.ne'] at u v
  rw [Real.log_one] at v
  unfold toll massLog
  linarith only [u, v, w]

end ForestMeet

end
