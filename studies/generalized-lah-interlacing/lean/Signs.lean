import Nodes
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

theorem product_sign (f : ℕ → ℝ) (hi : i ≤ n) (hl : ∀ j < i, 0 < f j)
    (hr : ∀ j, i ≤ j → j < n → f j < 0) :
    0 < (-1:ℝ)^(n-i) * ∏ j ∈ range n, f j := by
  have he : ∏ j ∈ range n, f j =
      (∏ j ∈ range i, f j) * ∏ j ∈ range (n-i), f (i+j) := by
    rw [← prod_range_add f i (n-i),Nat.add_sub_of_le hi]
  rw [he,mul_left_comm]
  refine mul_pos (prod_pos fun j hj => hl j (mem_range.mp hj)) ?_
  have hc : (-1:ℝ)^(n-i) = ∏ _j ∈ range (n-i), (-1:ℝ) := by simp
  rw [hc,← prod_mul_distrib]
  apply prod_pos
  intro j hj
  have hj' := mem_range.mp hj
  simpa using hr (i+j) (by omega) (by omega)

theorem Roots.sign (h : Roots n p u) (hi : i ≤ n) (hl : ∀ j < i, u j < x)
    (hr : ∀ j, i ≤ j → j < n → x < u j) :
    0 < (-1:ℝ)^(n-i) * Polynomial.eval x p := by
  obtain ⟨c,hc,rfl⟩ := h.repr
  rw [factors,eval_mul,eval_C,eval_prod,mul_left_comm]
  simp only [eval_sub,eval_X,eval_C]
  exact mul_pos hc (product_sign _ hi (fun j hj => sub_pos.mpr (hl _ hj))
      (fun j hj hk => sub_neg.mpr (hr _ hj hk)))

theorem Roots.mid_sign (h : Roots n p u) (hi : i < n) (hl : u i < x) (hr : x < u (i+1)) :
    0 < (-1:ℝ)^(n-(i+1)) * Polynomial.eval x p :=
  h.sign hi (fun j hj => (h.mono (by omega) hi.le).trans_lt hl)
    (fun j hj hj' => hr.trans_le (h.mono hj hj'.le))

theorem Roots.mid_ne (h : Roots n p u) (hi : i < n) (hl : u i < x) (hr : x < u (i+1)) :
    Polynomial.eval x p ≠ 0 := by
  have he := h.mid_sign hi hl hr
  intro hz
  simp [hz] at he

theorem Roots.diff_sign (h : Roots n p u) (hi : i < n) :
    0 < (-1:ℝ)^(n-(i+1)) * Polynomial.eval (u i) (derivative p) := by
  obtain ⟨c,hc,rfl⟩ := h.repr
  let f (j : ℕ) : ℝ := if j = i then 1 else u i - u j
  have hmi := mem_range.mpr hi
  have he : ∏ j ∈ range n, f j = ∏ j ∈ (range n).erase i, (u i-u j) := by
    rw [← prod_erase_mul _ f hmi,show f i = 1 from ite_eq_left rfl,mul_one]
    exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  have hs : 0 < (-1:ℝ)^(n-(i+1)) * ∏ j ∈ range n, f j := by
    refine product_sign f hi ?_ ?_
    · intro j hj
      by_cases hx : j=i
      · simp [f,hx]
      rw [show f j = _ from ite_eq_right hx]
      exact sub_pos.mpr (h.inc _ _ (by omega) hi.le)
    intro j hj hj'
    rw [show f j = _ from ite_eq_right (show j ≠ i by omega)]
    exact sub_neg.mpr (h.inc _ _ hj hj'.le)
  rw [he] at hs
  rw [factors,← mul_prod_erase _ _ hmi,derivative_mul,derivative_mul]
  simp only [derivative_C,zero_mul,zero_add,derivative_X_sub_C,one_mul,
    eval_mul,eval_add,eval_C,eval_X,eval_sub,sub_self,add_zero,eval_prod]
  rw [mul_left_comm]
  exact mul_pos hc hs

theorem bracket (hi : i < n) (a : ℝ) : (-1:ℝ)^(n-i) * a = -((-1:ℝ)^(n-(i+1)) * a) := by
  rw [show n-i=n-(i+1)+1 by omega,pow_succ]
  ring

end Lah
