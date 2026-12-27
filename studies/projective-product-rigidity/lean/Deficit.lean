import Coefficient

/-! # A two-variable moment bound with two optimal constants -/
namespace Projective
open Finset
noncomputable section

def UnitBox (x : ℝ) : Prop := -1 ≤ x ∧ x ≤ 1

def Bonds (T U V W : ℝ) : Prop :=
  0 < T ∧ -T ≤ U ∧ U ≤ T ∧ -T ≤ V ∧ V ≤ T ∧
    -T ≤ W ∧ W ≤ T ∧ U-V ≤ T-W ∧ V-U ≤ T-W

/-- Cross-ratio slack of the four cells after dividing out row and column scales. -/
def loss (a b T U V W : ℝ) : ℝ :=
  (1+a*b)^2 * ((T + a*U - b*V - a*b*W) * (T - a*U + b*V - a*b*W)) -
  (1-a*b)^2 * ((T + a*U + b*V + a*b*W) * (T - a*U - b*V + a*b*W))

def factor (a b : ℝ) : ℝ := a*b*(1-a^2)*(1-b^2)

variable {a b T U V W : ℝ}

theorem factor_pos (ha : Interior a) (hb : Interior b) : 0 < factor a b := by
  have h (t : ℝ) (ht : Interior t) : 0 < 1-t^2 := by nlinarith [ht.1, ht.2]
  exact mul_pos (mul_pos (mul_pos ha.1 hb.1) (h a ha)) (h b hb)

theorem loss_identity (a b T U V W : ℝ) :
    loss a b T U V W =
      factor a b * (2*T*(T-W) + (U+V)^2) +
      factor a b * (2*T*(T-W) - (U-V)^2) +
      4*a*b*a^2*(1-b^2) * (T*(T-W) - U*(U-V)) +
      4*a*b*(1-a^2)*b^2 * (T*(T-W) + V*(U-V)) +
      4*a*b*a^2*b^2 * ((T-W-(U-V))*(T-W+(U-V))) := by
  unfold loss factor
  ring

theorem loss_bound (ha : Interior a) (hb : Interior b) (h : Bonds T U V W) :
    factor a b * (2*T*(T-W) + (U+V)^2) ≤ loss a b T U V W := by
  obtain ⟨ht,hu,hu',hv,hv',hw,hw',hd,hd'⟩ := h
  have e : 0 ≤ (T-W-(U-V))*(T-W+(U-V)) := mul_nonneg (by linarith) (by linarith)
  have h1 : 0 ≤ 2*T*(T-W) - (U-V)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw') (show 0 ≤ T+W by linarith)]
  have h2 : 0 ≤ T*(T-W) - U*(U-V) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hd),
      mul_nonneg (show 0 ≤ T+U by linarith) (sub_nonneg.mpr hd')]
  have h3 : 0 ≤ T*(T-W) + V*(U-V) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hd'),
      mul_nonneg (show 0 ≤ T+V by linarith) (sub_nonneg.mpr hd)]
  have hab : 0 ≤ 4*a*b := mul_nonneg (mul_nonneg (by norm_num) ha.1.le) hb.1.le
  have haa : 0 ≤ 1-a^2 := by nlinarith [ha.1,ha.2]
  have hbb : 0 ≤ 1-b^2 := by nlinarith [hb.1,hb.2]
  rw [loss_identity]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg (mul_nonneg hab
    (sq_nonneg a)) (sq_nonneg b)) e)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg (mul_nonneg hab haa) (sq_nonneg b)) h3)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg (mul_nonneg hab (sq_nonneg a)) hbb) h2)
  exact le_add_of_nonneg_right (mul_nonneg (factor_pos ha hb).le h1)

theorem loss_zero (ha : Interior a) (hb : Interior b) (h : Bonds T U V W) :
    loss a b T U V W = 0 ↔ W = T ∧ U = 0 ∧ V = 0 := by
  constructor
  · intro he
    have hle := loss_bound ha hb h
    have hn : 2*T*(T-W) + (U+V)^2 ≤ 0 := le_of_not_gt fun hpos =>
      (mul_pos (factor_pos ha hb) hpos).not_ge (hle.trans he.le)
    obtain ⟨ht,_,_,_,_,_,hw',hd,hd'⟩ := h
    have hw : W = T := hw'.eq_or_lt.resolve_right fun hl =>
      (add_pos_of_pos_of_nonneg (mul_pos (by linarith : 0 < 2*T) (sub_pos.mpr hl))
        (sq_nonneg (U+V))).not_ge hn
    have hu : U+V = 0 := by
      rw [hw, sub_self, mul_zero, zero_add] at hn
      exact sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))
    exact ⟨hw, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    unfold loss
    ring

/-- Opposite constant endpoint labels force the coefficient of dispersion. -/
theorem dispersion_sharp (a b : ℝ) :
    loss a b 1 1 (-1) (-1) = factor a b * (2*1*(1-(-1)) + (1+(-1))^2) := by
  unfold loss factor
  ring

/-- A common sign with an arbitrary mass imbalance forces the square term. -/
theorem imbalance_sharp (a b T U : ℝ) :
    loss a b T U U T = factor a b * (U+U)^2 := by
  unfold loss factor
  ring

end
end Projective
