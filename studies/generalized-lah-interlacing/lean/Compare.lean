import Euler
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

def ratio (n : ℕ) (u : ℕ → ℝ) (a x : ℝ) : ℝ :=
  a + ∑ j ∈ range n, x / (x-u j)

theorem Roots.ratio_mul (h : Roots n p u) (a : ℝ) (hi : i < n) (hl : u i < x)
    (hr : x < u (i+1)) :
    ratio n u a x * Polynomial.eval x p = Polynomial.eval x (E a p) := by
  have hn (j : ℕ) (hj : j ∈ range n) : x-u j ≠ 0 := by
    have hj' := mem_range.mp hj
    apply sub_ne_zero.mpr
    by_cases hx : j ≤ i
    · exact ((h.mono hx hi.le).trans_lt hl).ne'
    exact (hr.trans_le (h.mono (by omega) hj'.le)).ne
  have hs : (∑ j ∈ range n, x / (x-u j)) * ∏ j ∈ range n, (x-u j) =
      x * ∑ i ∈ range n, ∏ j ∈ (range n).erase i, (x-u j) := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_prod_erase _ (fun k => x-u k) hj,← mul_assoc,div_mul_cancel₀ _ (hn _ hj)]
  obtain ⟨c,_,rfl⟩ := h.repr
  rw [ratio,E,factors,derivative_mul,derivative_prod_finset]
  simp only [derivative_C,derivative_X_sub_C,mul_one,zero_mul,zero_add,
    eval_add,eval_mul,eval_C,eval_X,eval_finsetSum,eval_prod,eval_sub]
  linear_combination c * hs

theorem Roots.ratio_zero (h : Roots n p u) (ht : Roots n (E a p) v)
    (hs : Shifts n u v) (hi : i < n) : ratio n u a (v i) = 0 := by
  obtain ⟨hl,hr⟩ := hs i hi
  have hz := h.ratio_mul a hi hl hr
  rw [ht.eval hi] at hz
  exact (mul_eq_zero.mp hz).resolve_right (h.mid_ne hi hl hr)

theorem Roots.ratio_pos (h : Roots n p u) (ht : Roots n (E a p) v) (hs : Shifts n u v)
    (hi : i < n) (hl : u i < x) (hr : x < u (i+1)) (hp : 0 < ratio n u a x) : v i < x := by
  have he := mul_pos hp (h.mid_sign hi hl hr)
  rw [mul_left_comm,h.ratio_mul _ hi hl hr] at he
  by_contra! hx
  rcases hx.eq_or_lt with rfl | hlt
  · simp [ht.eval hi] at he
  have H : 0 < (-1:ℝ)^(n-i) * Polynomial.eval x (E a p) := by
    apply ht.sign hi.le
    · intro j hj
      exact (hs j (by omega)).2.trans_le ((h.mono hj hi.le).trans hl.le)
    intro j hj hj'
    exact hlt.trans_le (ht.mono hj hj'.le)
  rw [bracket hi] at H
  linarith

theorem term_le (hx : x < 0) (hab : a ≤ b) (hside : b < x ∨ x < a) :
    x / (x-b) ≤ x / (x-a) := by
  have hd : 0 < (x-b)*(x-a) := by
    rcases hside with h | h
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hab.trans_lt h))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (h.trans_le hab)) (sub_neg.mpr h)
  apply (mul_le_mul_iff_of_pos_right hd).mp
  rw [← mul_assoc,div_mul_cancel₀ _ (left_ne_zero_of_mul hd.ne'),
    mul_comm (x-b),← mul_assoc,div_mul_cancel₀ _ (right_ne_zero_of_mul hd.ne')]
  nlinarith

theorem ratio_lt (h : Nodes n u) (g : Nodes (n+1) w) (hab : a ≤ b)
    (hw : ∀ j < n, w j ≤ u j) (hi : i < n)
    (hl : u i < x) (hr : x < w (i+1)) : ratio n u a x < ratio (n+1) w b x := by
  have hwx := hr.trans_le (g.mono hi (by omega : n ≤ n+1))
  have hx := hwx.trans (g.neg (by omega))
  rw [ratio,ratio,sum_range_succ]
  apply add_lt_add_of_le_of_lt hab
  refine lt_add_of_le_of_pos (sum_le_sum ?_) (div_pos_of_neg_of_neg hx (sub_neg.mpr hwx))
  intro j hj
  have hj' := mem_range.mp hj
  apply term_le hx (hw j hj')
  by_cases hij : j ≤ i
  · exact Or.inl ((h.mono hij hi.le).trans_lt hl)
  exact Or.inr (hr.trans_le (g.mono (by omega) (by omega)))

theorem compare_shift {t : ℕ → ℝ} (h : Roots n p u) (g : Roots (n+1) q w)
    (h' : Roots n (E a p) v) (g' : Roots (n+1) (E b q) t)
    (hs : Shifts n u v) (gs : Shifts (n+1) w t) (hab : a ≤ b)
    (hw : ∀ i < n, w i ≤ u i) (hi : i < n) : t i < v i := by
  obtain ⟨hl,hr⟩ := hs i hi
  rcases lt_or_ge (v i) (w (i+1)) with hy | hy
  · refine g.ratio_pos g' gs (by omega) ((hw _ hi).trans_lt hl) hy ?_
    rw [← h.ratio_zero h' hs hi]
    exact ratio_lt h.toNodes g.toNodes hab hw hi hl hy
  exact (gs i (by omega)).2.trans_le hy

end Lah
