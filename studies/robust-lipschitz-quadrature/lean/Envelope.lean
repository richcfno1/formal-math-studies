import Canopy

/-! A directed bound compares two signals using only their intact common sites. -/
open Finset intervalIntegral
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {g : ZMod n → ℝ} {D : Finset (ZMod n)} {c : ℝ}

theorem march (g x : ZMod n → ℝ) (hD : D ≠ univ)
    (h0 : ∀ i ∉ D, x i ≤ c) (h : ∀ i, x (i+1) ≤ x i + 2*g i) (i : ZMod n) :
    x i ≤ c + 2 * past g D i := by
  induction i using WellFounded.induction (measure (age D)).wf with
  | h i ih =>
    by_cases hi : i ∈ D
    · have hi' : i-1+1 ∈ D := by rwa [sub_add_cancel]
      have hs := age_step hD hi'
      have hp := past_step g hD hi'
      have hx := h (i-1)
      rw [sub_add_cancel] at hs hp hx
      have hlt : age D (i-1) < age D i := by omega
      linarith only [ih (i-1) hlt, hp, hx]
    simpa only [past_zero g hi, mul_zero, add_zero] using (h0 i hi)

theorem retreat (g x : ZMod n → ℝ) (hD : D ≠ univ)
    (h0 : ∀ i ∉ D, x i ≤ c) (h : ∀ i, x i ≤ x (i+1) + 2*g i) (i : ZMod n) :
    x i ≤ c + 2 * future g D i := by
  have h₀ : ∀ j ∉ reverseSet D, x (-j) ≤ c := by
    intro j hj
    exact h0 _ (by simpa [reverseSet] using hj)
  have h' (j : ZMod n) : x (-(j+1)) ≤ x (-j) + 2 * reverseMesh g j := by
    rw [show -(j+1) = -j-1 by ring]
    simpa only [reverseMesh, sub_add_cancel] using h (-j-1)
  have he := march _ (fun j => x (-j)) (reverse_proper hD) h₀ h' (-i)
  rwa [neg_neg] at he

variable {f h : Signal n}

theorem increment (_hg : Mesh g) (hf : Model g f) (hh : Model g h)
    (i : ZMod n) (x y : ℝ) (hx : x ∈ Set.Icc 0 (g i)) (hy : y ∈ Set.Icc 0 (g i)) :
    f i x - h i x ≤ f i y - h i y + 2 * |x-y| := by
  have he := hh.2.2 i y hy x hx
  rw [abs_sub_comm] at he
  linarith only [hf.2.2 i x hx y hy, he]

theorem dominate (hg : Mesh g) (hf : Model g f) (hh : Model g h) (hD : D ≠ univ)
    (h0 : ∀ i ∉ D, f i 0 - h i 0 ≤ c) (i : ZMod n) (x : ℝ) (hx : x ∈ Set.Icc 0 (g i)) :
    f i x - h i x ≤ c + 2 * roof g D i x := by
  have L (j) := Set.left_mem_Icc.mpr (hg.1 j)
  have R (j) := Set.right_mem_Icc.mpr (hg.1 j)
  have hl (j) : f (j+1) 0 - h (j+1) 0 ≤ f j 0 - h j 0 + 2 * g j := by
    simpa only [hf.2.1 j, hh.2.1 j, sub_zero, abs_of_nonneg (hg.1 j)] using
      increment hg hf hh j _ _ (R j) (L j)
  have hr (j) : f j 0 - h j 0 ≤ f (j+1) 0 - h (j+1) 0 + 2 * g j := by
    simpa only [hf.2.1 j, hh.2.1 j, zero_sub, abs_neg, abs_of_nonneg (hg.1 j)] using
      increment hg hf hh j _ _ (L j) (R j)
  have h₁ := march g (fun j => f j 0 - h j 0) hD h0 hl i
  have h₂ := retreat g (fun j => f j 0 - h j 0) hD h0 hr (i+1)
  have h₃ := increment hg hf hh i x _ hx (L i)
  have h₄ := increment hg hf hh i x _ hx (R i)
  rw [sub_zero, abs_of_nonneg hx.1] at h₃
  rw [hf.2.1 i, hh.2.1 i, abs_of_nonpos (sub_nonpos.mpr hx.2)] at h₄
  unfold roof tent
  rcases le_total (past g D i + x) (future g D (i+1) + g i - x) with ha | ha
  · rw [min_eq_left ha]
    linarith only [h₁, h₃]
  · rw [min_eq_right ha]
    linarith only [h₂, h₄]

theorem compare (hg : Mesh g) (hf : Model g f) (hh : Model g h) (hD : D ≠ univ)
    (h0 : ∀ i ∉ D, f i 0 - h i 0 ≤ c) :
    area g f - area g h ≤ c + loss g D / 2 := by
  have hcmp (i : ZMod n) :
      (∫ x in (0 : ℝ)..g i, f i x) - (∫ x in (0 : ℝ)..g i, h i x) ≤
        g i*c + 2 * (∫ x in (0 : ℝ)..g i, roof g D i x) := by
    have h₁ := (hf.1 i).intervalIntegrable (μ := MeasureTheory.volume) 0 (g i)
    have h₂ := (hh.1 i).intervalIntegrable (μ := MeasureTheory.volume) 0 (g i)
    have h₃ := ((roof_model hg hD).1 i).intervalIntegrable (μ := MeasureTheory.volume) 0 (g i)
    have he := integral_mono_on (hg.1 i) (h₁.sub h₂)
      (intervalIntegrable_const.add (h₃.const_mul 2)) (dominate hg hf hh hD h0 i)
    rw [integral_sub h₁ h₂, integral_add intervalIntegrable_const (h₃.const_mul 2),
      integral_const, integral_const_mul, sub_zero, smul_eq_mul] at he
    exact he
  have he := sum_le_sum (s := univ) (fun i _ => hcmp i)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hg.2, one_mul] at he
  rw [← roof_area hg hD]
  unfold area
  linarith only [he]

end Robust
