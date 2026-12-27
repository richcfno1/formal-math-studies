import Obstacle

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

namespace Net
variable (G : Net ι)

variable {l u f g w a : ι → ℝ}

omit [Fintype ι] in
theorem width_ok (h : l ≤ u) : 0 ≤ u-l := fun i => sub_nonneg.mpr (h i)

/-- Uniform increment bound, allowing arbitrary signs and simultaneous shocks. -/
theorem envelope (h : l ≤ u) (hd : g-f ≤ a) :
    G.sol l u g - G.sol l u f ≤ G.sol 0 (u-l) a := by
  apply G.subsolution (width_ok h)
  · exact fun i => sub_le_sub (G.upper l u g i) (G.lower h f i)
  intro i hi
  have hc : G.sol l u f i < G.sol l u g i := sub_pos.mp hi
  rw [G.mix_sub]
  have hh : g i - f i ≤ a i := hd i
  simp only [Pi.sub_apply]
  linarith only [hh,G.above ((G.lower h f i).trans_lt hc),
    G.below (hc.trans_le (G.upper l u g i))]

theorem at_zero (h : 0 ≤ w) : G.sol 0 w 0 = 0 := by
  apply le_antisymm _ (G.lower h 0)
  apply G.supersolution le_rfl
  simp [mix_zero]

def anchor (l : ι → ℝ) := l - G.mix l

theorem anchored (h : l ≤ u) (d : ι → ℝ) :
    G.sol l u (G.anchor l + d) = G.sol 0 (u-l) d + l := by
  have ht := G.translate (f := d) (width_ok h) l
  have he : d+l-G.mix l = G.anchor l + d := by
    ext
    simp only [anchor,Pi.sub_apply,Pi.add_apply]
    ring
  rw [he,zero_add,sub_add_cancel] at ht
  exact ht.symm

theorem sharp (h : l ≤ u) (d : ι → ℝ) :
    G.sol l u (G.anchor l + d) - G.sol l u (G.anchor l) = G.sol 0 (u-l) d := by
  have hz := G.anchored h 0
  rw [add_zero,G.at_zero (width_ok h),zero_add] at hz
  rw [hz,G.anchored h,add_sub_cancel_right]

theorem least_bound (h : l ≤ u) (a z : ι → ℝ) :
    (∀ f g, g-f ≤ a → G.sol l u g - G.sol l u f ≤ z) ↔ G.sol 0 (u-l) a ≤ z := by
  refine ⟨fun hb => ?_,fun hb _ _ hd => (G.envelope h hd).trans hb⟩
  rw [← G.sharp h a]
  exact hb _ _ (by rw [add_sub_cancel_left])

omit [Fintype ι] in
theorem symmetric (hw : 0 ≤ w) : -w ≤ w :=
  fun i => neg_le_self (hw i)

theorem reflect (hw : 0 ≤ w) (f : ι → ℝ) :
    G.sol (-w) w (-f) = -G.sol (-w) w f := by
  symm
  apply (G.characterization (symmetric hw)).mpr
  have he (x : ι → ℝ) : G.mix (-x) = -G.mix x := by
    simpa [mix_zero] using G.mix_sub 0 x
  refine ⟨fun i => neg_le_neg (G.upper (-w) w f i),?_,?_,?_⟩
  · intro i
    have hh : -(w i) ≤ G.sol (-w) w f i := G.lower (symmetric hw) f i
    simpa only [Pi.neg_apply,neg_neg] using neg_le_neg hh
  · intro i hi
    rw [he]
    simp only [Pi.neg_apply] at hi ⊢
    linarith only [G.below (neg_lt_neg_iff.mp hi)]
  · intro i hi
    rw [he]
    simp only [Pi.neg_apply] at hi ⊢
    linarith only [G.above (show (-w) i < G.sol (-w) w f i by
      simp only [Pi.neg_apply]; linarith)]

theorem positive (hw : 0 ≤ w) (ha : 0 ≤ a) :
    G.sol (-w) w a = G.sol 0 w a := by
  symm
  apply (G.characterization (symmetric hw)).mpr
  have hx := G.lower hw a
  refine ⟨fun i => (neg_nonpos.mpr (hw i)).trans (hx i),G.upper 0 w a,?_,fun i => G.below⟩
  intro i _
  rcases (hx i).eq_or_lt with hh|h
  · rw [← hh]
    exact add_nonneg (ha i) (G.mix_pos hx i)
  exact G.above h

/-- The small-signal response on the half box scales to the entire possible spread. -/
theorem twice (hw : 0 ≤ w) (a : ι → ℝ) :
    G.sol 0 (w- -w) (a+a) = G.sol 0 w a + G.sol 0 w a := by
  symm
  apply (G.characterization (width_ok (symmetric hw))).mpr
  refine ⟨fun i => add_nonneg (G.lower hw a i) (G.lower hw a i),?_,?_,?_⟩
  · simp only [sub_neg_eq_add]
    exact fun i => add_le_add (G.upper 0 w a i) (G.upper 0 w a i)
  · intro i hi
    rw [G.mix_add]
    simp only [Pi.zero_apply,Pi.add_apply] at hi ⊢
    linarith only [G.above (show (0 : ι → ℝ) i < G.sol 0 w a i by
      simp only [Pi.zero_apply]; linarith)]
  · intro i hi
    rw [G.mix_add]
    simp only [sub_neg_eq_add,Pi.add_apply] at hi ⊢
    linarith only [G.below (show G.sol 0 w a i < w i by linarith)]

end Net
end Preview
