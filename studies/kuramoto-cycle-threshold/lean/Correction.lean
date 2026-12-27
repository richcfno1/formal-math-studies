import Tangent

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

theorem arc_control_pos {x y : ℝ} (hs : s ≤ 1) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ s) :
    cos (arcsin s) * (arcsin y - arcsin x) ≤ y - x := by
  have hl := arcsin_nonneg.mpr hx
  have hu := arcsin_nonneg.mpr (hx.trans h)
  have hh := arcsin_le_arcsin h
  have hπ (u) : arcsin u ≤ π := by linarith [arcsin_le_pi_div_two u,pi_pos]
  have ht := tangent_sin (show arcsin y ∈ Set.Icc 0 π from ⟨hu,hπ _⟩)
    (show arcsin x ∈ Set.Icc 0 π from ⟨hl,hπ _⟩)
  rw [sin_arcsin (by linarith) (by linarith), sin_arcsin (by linarith) (by linarith)] at ht
  have hc := cos_le_cos_of_nonneg_of_le_pi hu (hπ s) (arcsin_le_arcsin hy)
  linarith only [ht,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hh)]

theorem arc_control {x y : ℝ} (hs : s ≤ 1) (hx : -s ≤ x) (h : x ≤ y) (hy : y ≤ s) :
    cos (arcsin s) * (arcsin y - arcsin x) ≤ y - x := by
  rcases le_total 0 x with h0|h0
  · exact arc_control_pos hs h0 h hy
  rcases le_total y 0 with h1|h1
  · have hh := arc_control_pos hs (neg_nonneg.mpr h1) (neg_le_neg h) (by linarith)
    rw [arcsin_neg, arcsin_neg] at hh
    linarith
  · have ha := arc_control_pos hs (x := 0) le_rfl h1 hy
    have hb := arc_control_pos hs (x := 0) le_rfl (neg_nonneg.mpr h0) (by linarith)
    rw [arcsin_neg,arcsin_zero] at hb
    rw [arcsin_zero] at ha
    linarith

theorem score_control (hn : 3 ≤ n) (hk : 2*k ≤ n)
    {q : ℝ} (hs : s ≤ 1) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ s) :
    cos (arcsin s) * (score n k s r - score n k s q) ≤ (n : ℝ)*(q-r) := by
  have hn' := size_real hn
  have hk' := card_limit.mp hk
  have hm : (k : ℝ) < n - 1 := by linarith
  have ha := level_bounds (by linarith) hk' hm (hr.trans hrq) s
  have hb := level_bounds (by linarith) hk' hm hr s
  have hm' : level n (n-1) k s q ≤ level n (n-1) k s r := by
    have hh := mul_le_mul_of_nonneg_right hrq
      (div_nonneg (sub_nonneg.mpr hk') (sub_pos.mpr hm).le)
    unfold level
    linarith
  have hL : -s ≤ tip s q := by unfold tip; linarith
  have h1 := arc_control hs hL (show tip s q ≤ tip s r by unfold tip; linarith)
    (show tip s r ≤ s by unfold tip; linarith)
  have h2 := arc_control hs (hL.trans ha.1) hm' hb.2
  have hu := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have hv := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hm).le
  unfold score value
  linarith only [hu,hv,mass_identity hm n s r,mass_identity hm n s q]

theorem exact_correction (hn : 3 ≤ n) (hk : 2*k ≤ n) (s r : ℝ) :
    score n k s r = arcsin s + arcsin (tip s r) +
      (n - 2 : ℝ) * mix s r ((k-1 : ℝ)/(n-2 : ℝ)) := by
  have hp : 0 < (n : ℝ) - 2 := by linarith [size_real hn]
  have hd : 0 < (n : ℝ) - 1 - k := by linarith [size_real hn, card_limit.mp hk]
  have hc : 0 < 1 - (k-1 : ℝ)/(n-2 : ℝ) :=
    sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have he : level 1 1 ((k-1 : ℝ)/(n-2 : ℝ)) s r = level n (n-1) k s r := by
    unfold level
    congr 2
    rw [div_eq_div_iff hc.ne' hd.ne']
    field_simp
    ring
  unfold score mix value
  rw [he]
  field_simp
  ring

theorem finite_lower (hn : 3 ≤ n) (hs : 0 < s) (hs' : s ≤ 1)
    {R L : ℝ} (hR : Threshold n s 0 R) (hL : Uniform s 0 L) :
    cos (arcsin s) * (arcsin s - arcsin (2*L-s)) ≤ (n : ℝ)*(R-L) := by
  obtain ⟨k,hk0,hk,he⟩ := minimizer_nonzero hn hs hs' hR
  have hp : 0 < (n : ℝ) - 2 := by linarith [size_real hn]
  have hkl : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hz : (k-1 : ℝ)/(n-2 : ℝ) ∈ interval :=
    ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith [card_limit.mp hk])⟩
  have ha := (hL.2.2 L hL.1).mpr le_rfl
  have hb := (all_sizes_test (d := 0) hs' hL.1 hL.2.1).mp ha _ hz
  simp only [mul_zero] at ha
  rw [abs_zero] at hb
  have hr := (threshold_rule hn hs' hR hL.1).mp (ha n hn)
  have H := score_control hn hk hs' hL.1 hr hR.2.1
  rw [he,exact_correction hn hk,tip,show s-2*L = -(2*L-s) by ring,arcsin_neg] at H
  have hc : 0 ≤ cos (arcsin s) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (neg_pi_div_two_le_arcsin _) (arcsin_le_pi_div_two _)
  linarith only [H,mul_nonneg hc (mul_nonneg hp.le hb)]

end PhaseLock
