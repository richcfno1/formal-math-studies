import Contraction

/-! # Matching upper bound and quantitative comparison to the coefficient gap -/
namespace Projective

theorem loss_upper {a b T U V W : ℝ} (ha : Interior a) (hb : Interior b) (h : Bonds T U V W) :
    loss a b T U V W ≤ 4*a*b * (2*T*(T-W) + (U+V)^2) := by
  obtain ⟨ht,hu,hu',hv,hv',hw,hw',hd,hd'⟩ := h
  have ht' := mul_nonneg ht.le (sub_nonneg.mpr hw')
  let E := 2*T*(T-W) + (U+V)^2
  have h0 : T*(T-W)+U*V ≤ E := by
    unfold E
    nlinarith [sq_nonneg (U-V),sq_nonneg (U+V)]
  have h1 : T*(T-W) - U*(U-V) ≤ E := by
    unfold E
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hd'),
      mul_nonneg (show 0 ≤ T+U by linarith) (sub_nonneg.mpr hd),sq_nonneg (U+V)]
  have h2 : T*(T-W) + V*(U-V) ≤ E := by
    unfold E
    nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hd),
      mul_nonneg (show 0 ≤ T+V by linarith) (sub_nonneg.mpr hd'),sq_nonneg (U+V)]
  have h3 : (T-W)^2 - (U-V)^2 ≤ E := by
    unfold E
    nlinarith [mul_nonneg (sub_nonneg.mpr hw') (show 0 ≤ T+W by linarith),
      sq_nonneg (U+V),sq_nonneg (U-V)]
  have h4 : 0 ≤ 4*a*b := mul_nonneg (mul_nonneg (by norm_num) ha.1.le) hb.1.le
  have ha' : 0 ≤ 1-a^2 := by nlinarith [ha.1,ha.2]
  have hb' : 0 ≤ 1-b^2 := by nlinarith [hb.1,hb.2]
  have e0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg (mul_nonneg h4 ha') hb')
  have e1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg h4 (sq_nonneg a)) hb')
  have e2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg h4 ha') (sq_nonneg b))
  have e3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg h4 (sq_nonneg a)) (sq_nonneg b))
  unfold loss
  change _ ≤ 4*a*b*E
  linarith only [e0,e1,e2,e3]

variable {I J : Type} {D : Matrix I J ℝ} {c t m M : ℝ} {i j : I} {k l : J}

theorem gap_steps (ht : 0 ≤ t) (hc : c < 1) (h : t ≤ c)
    (h₁ : m ≤ D i l * D j k) (h₂ : m ≤ D i k * D j l) :
    4*(c-t)*m ≤ gap D c i j k l - gap D t i j k l := by
  have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2+c+t by linarith)
  have hn := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-c-t by linarith)
  unfold gap
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hn]

theorem gap_steps_upper (ht : 0 ≤ t) (hc : c < 1) (h : t ≤ c)
    (h₁ : D i l * D j k ≤ M) (h₂ : D i k * D j l ≤ M) :
    gap D c i j k l - gap D t i j k l ≤ 4*(c-t)*M := by
  have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2+c+t by linarith)
  have hn := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-c-t by linarith)
  unfold gap
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hn]

end Projective
