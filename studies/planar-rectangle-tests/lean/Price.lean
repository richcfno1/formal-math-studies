import Layouts

/-! Exact evaluation at all triangle side lengths. -/

namespace RectTest
noncomputable section

def factor (x y : ℝ) : ℝ := (x-2) * (y-2) * (x*y-2)

theorem difference (x y : ℝ) :
    value X x y - value Y x y = factor x y := by
  simp [X, Y, value, factor]
  ring

def price (L : List (ℕ × ℕ)) (a b c : ℝ) : ℝ :=
  let d := (a+b+c)/2
  value L ((2 : ℝ)^(a/d)) ((2 : ℝ)^(b/d))

theorem line (a b c : ℝ) (ht : 0 < a+b+c)
    (h : a = b+c ∨ b = a+c ∨ c = a+b) :
    price X a b c = price Y a b c := by
  let d := (a+b+c)/2
  have hd : 0 < d := by dsimp [d]; linarith
  apply sub_eq_zero.mp
  change value X ((2 : ℝ)^(a/d)) ((2 : ℝ)^(b/d)) -
    value Y ((2 : ℝ)^(a/d)) ((2 : ℝ)^(b/d)) = 0
  rw [difference, factor]
  rcases h with h | h | h
  · have he : a/d = 1 := (div_eq_one_iff_eq hd.ne').2 (by dsimp [d]; linarith)
    rw [he, Real.rpow_one, sub_self, zero_mul, zero_mul]
  · have he : b/d = 1 := (div_eq_one_iff_eq hd.ne').2 (by dsimp [d]; linarith)
    rw [he, Real.rpow_one, sub_self, mul_zero, zero_mul]
  · have he : (a+b)/d = 1 := (div_eq_one_iff_eq hd.ne').2 (by dsimp [d]; linarith)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← add_div, he,
      Real.rpow_one, sub_self, mul_zero]

theorem interior (a b c : ℝ)
    (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) :
    price Y a b c < price X a b c := by
  let d := (a+b+c)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have h2 : (1 : ℝ) < 2 := by norm_num
  have ha' : (2 : ℝ)^(a/d) < 2 :=
    (Real.rpow_lt_rpow_of_exponent_lt h2
      ((div_lt_one hd).2 (show a < d by dsimp [d]; linarith))).trans_eq (Real.rpow_one _)
  have hb' : (2 : ℝ)^(b/d) < 2 :=
    (Real.rpow_lt_rpow_of_exponent_lt h2
      ((div_lt_one hd).2 (show b < d by dsimp [d]; linarith))).trans_eq (Real.rpow_one _)
  have hc' : (2 : ℝ) < (2 : ℝ)^(a/d)*(2 : ℝ)^(b/d) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← add_div]
    exact (Real.rpow_one (2 : ℝ)).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt h2
      ((one_lt_div hd).2 (show d < a+b by dsimp [d]; linarith)))
  apply sub_pos.mp
  unfold price
  dsimp only
  rw [difference, factor]
  exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ha') (sub_neg.mpr hb')) (sub_pos.mpr hc')

theorem powers (a b c : ℝ)
    (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) (n : ℕ) (hn : 0 < n) :
    price Y a b c ^ n < price X a b c ^ n := by
  apply pow_lt_pow_left₀ (interior a b c ha hb hc) _ hn.ne'
  simp only [price, value, Y, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  positivity

theorem distinct : ¬ X.Perm Y := by
  intro h
  have he := h.length_eq
  simp [X,Y] at he

end
end RectTest
