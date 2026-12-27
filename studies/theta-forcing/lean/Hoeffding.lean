import Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv

/-! A finite version of Hoeffding's lemma for functions with values in [0,1]. -/

namespace Theta

theorem exp_chord (x u : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (u * x) ≤ 1 - x + x * Real.exp u := by
  have ht (y : ℝ) : (y - u * x + 1) * Real.exp (u * x) ≤ Real.exp y := by
    have h := Real.add_one_le_exp (y - u * x)
    rw [Real.exp_sub] at h
    exact (le_div_iff₀ (Real.exp_pos _)).mp h
  have h₀ := mul_le_mul_of_nonneg_left (ht 0) (sub_nonneg.mpr hx1)
  rw [Real.exp_zero] at h₀
  linarith only [h₀, mul_le_mul_of_nonneg_left (ht u) hx]

theorem tangent_min (f d : ℝ → ℝ) (h : ∀ x, HasDerivAt f (d x) x)
    (hm : Monotone d) (hz : d 0 = 0) (u : ℝ) : f 0 ≤ f u := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d hu hc.continuousOn (fun x _ => h x)
    have h₁ := (hm ht.2.le).trans_eq hz
    rw [he] at h₁
    exact sub_nonpos.mp (by simpa only [zero_mul] using
      (div_le_iff₀ (sub_pos.mpr hu)).mp h₁)
  · exact le_rfl
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d hu hc.continuousOn (fun x _ => h x)
    have h₁ := hz.symm.trans_le (hm ht.1.le)
    rw [he] at h₁
    exact sub_nonneg.mp (by simpa only [zero_mul] using
      (le_div_iff₀ (sub_pos.mpr hu)).mp h₁)

/-- The log generating function of a Bernoulli variable has second derivative
at most 1/4 at every tilt, including the cases a=0 and a=1. -/
theorem bernoulli_bound (a u : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - a + a * Real.exp u ≤ Real.exp (u ^ 2 / 8 + a * u) := by
  let b := fun x : ℝ => 1 - a + a * Real.exp x
  have hb (x : ℝ) : 0 < b x := by
    rcases ha.eq_or_lt with h | h
    · simp [b, ← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha1) (mul_pos h (Real.exp_pos x))
  have db (x : ℝ) : HasDerivAt b (a * Real.exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul a).const_add (1 - a)
  let F := fun x : ℝ => x ^ 2 / 8 + a * x - Real.log (b x)
  let d := fun x : ℝ => x / 4 + a - a * Real.exp x / b x
  have hF (x : ℝ) : HasDerivAt F (d x) x := by
    have hx := hasDerivAt_id' x
    have h := ((((hx.fun_pow 2).div_const 8).fun_add (hx.const_mul a)).fun_sub
      ((db x).log (hb x).ne'))
    convert h using 1
    unfold d
    norm_num
    ring
  let d₂ := fun x : ℝ =>
    1 / 4 - (a * Real.exp x * b x - a * Real.exp x * (a * Real.exp x)) / b x ^ 2
  have hd (x : ℝ) : HasDerivAt d (d₂ x) x :=
    (((hasDerivAt_id' x).div_const 4).add_const a).fun_sub
      (((Real.hasDerivAt_exp x).const_mul a).fun_div (db x) (hb x).ne')
  have hm : Monotone d := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro x
    change 0 ≤ 1 / 4 - _ / b x ^ 2
    rw [sub_nonneg, div_le_iff₀ (pow_pos (hb x) 2)]
    linarith only [sq_nonneg (b x - 2 * (a * Real.exp x))]
  have h₀ : b 0 = 1 := by simp [b]
  have hz : d 0 = 0 := by simp [d, h₀]
  have h := tangent_min F d hF hm hz u
  simp only [F, h₀, Real.log_one, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, mul_zero,
    add_zero, sub_zero, sub_nonneg] at h
  exact (Real.exp_log (hb u)).symm.trans_le (Real.exp_le_exp.mpr h)

theorem mgf_bound {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (u : ℝ) :
    (avg fun x => Real.exp (u * (f x - avg f))) ≤ Real.exp (u ^ 2 / 8) := by
  have ha := avg_nonneg fun x => (hf x).1
  have ha1 := (avg_mono fun x => (hf x).2).trans_eq (avg_const V 1)
  have h := avg_mono fun x => exp_chord (f x) u (hf x).1 (hf x).2
  rw [avg_add, avg_sub, avg_const, avg_mul_right] at h
  have hk := h.trans (bernoulli_bound (avg f) u ha ha1)
  rw [Real.exp_add, mul_comm (avg f)] at hk
  simp only [mul_sub, Real.exp_sub, div_eq_mul_inv, avg_mul_right]
  exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr hk

end Theta
