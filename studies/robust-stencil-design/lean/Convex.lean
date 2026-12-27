import Midpoint

/-! The ordered grid cost obeys a strict geometric midpoint inequality. -/

noncomputable section
namespace Stencil
open Finset
variable {I : Type*} [Fintype I] [LinearOrder I] {x y : Nodes I} {i j : I} {k : ℕ}

omit [Fintype I] in
theorem middle_product (hx : Grid x) (hy : Grid y) (s : Finset I) :
    ∏ a ∈ s, middle x y a = gm (∏ a ∈ s, x a) (∏ a ∈ s, y a) := by
  unfold middle gm
  rw [← prod_mul_distrib,Real.sqrt_prod _ (fun a _ => mul_nonneg (hx.2 a).1.le (hy.2 a).1.le)]

theorem den_gain (hx : Grid x) (hy : Grid y) (hij : i ≠ j) :
    (1+cross x y i j) * gm (den x i) (den y i) ≤ den (middle x y) i := by
  have hj := other_iff.mpr hij.symm
  have hh : gm (den x i) (den y i) = ∏ a ∈ others i, gm (gap x i a) (gap y i a) := by
    unfold den gm
    rw [← prod_mul_distrib,Real.sqrt_prod _ (x := fun a => gap x i a * gap y i a) (fun _ _ =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  rw [hh,den,← prod_erase_mul _ _ hj,← prod_erase_mul (others i) (gap (middle x y) i) hj,
    mul_left_comm]
  exact mul_le_mul (prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
    (fun a _ => gap_compare hx hy i a)) (gap_gain hx hy i j)
    (mul_nonneg (by unfold cross; positivity) (Real.sqrt_nonneg _))
    (prod_nonneg (fun _ _ => abs_nonneg _))

theorem den_middle (hx : Grid x) (hy : Grid y) (i : I) :
    gm (den x i) (den y i) ≤ den (middle x y) i := by
  unfold den gm
  rw [← prod_mul_distrib,Real.sqrt_prod _ (x := fun a => gap x i a * gap y i a) (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun a _ => gap_compare hx hy i a)

theorem row_gain (hx : Grid x) (hy : Grid y) {w : ℝ}
    (hd : w * gm (den x i) (den y i) ≤ den (middle x y) i) (k : ℕ) :
    2 * (w * row k (middle x y) i) ≤ row k x i + row k y i := by
  unfold row
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  apply le_trans _ (gm_am (term_pos hx i s).le (term_pos hy i s).le)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hd' : 0 < gm (den x i) (den y i) := Real.sqrt_pos.mpr
    (mul_pos (den_pos hx i) (den_pos hy i))
  have hg := den_pos (gm_grid hx hy) i
  have hm : gm (term x i s) (term y i s) =
      (∏ a ∈ s, middle x y a) / gm (den x i) (den y i) := by
    rw [middle_product hx hy]
    unfold term gm
    rw [div_mul_div_comm,Real.sqrt_div (mul_nonneg
      (prod_nonneg (fun a _ => (hx.2 a).1.le)) (prod_nonneg (fun a _ => (hy.2 a).1.le)))]
  rw [hm,term,← mul_div_assoc,div_le_div_iff₀ hg hd']
  rw [mul_right_comm]
  exact (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left hd (prod_nonneg (fun a _ => ((gm_grid hx hy).2 a).1.le)))

theorem row_middle (hx : Grid x) (hy : Grid y) (i : I) (k : ℕ) :
    2 * row k (middle x y) i ≤ row k x i + row k y i := by
  simpa using row_gain hx hy (w := 1) (by rw [one_mul]; exact den_middle hx hy i) k

theorem cost_gain (hx : Grid x) (hy : Grid y) (hij : i ≠ j) (k : ℕ) :
    2*cost k (middle x y) + 2*cross x y i j * row k (middle x y) i ≤
      cost k x + cost k y := by
  have h := sum_le_sum (s := others i) (fun a _ => row_middle hx hy a k)
  rw [← mul_sum,sum_add_distrib] at h
  have he (z : Nodes I) : cost k z = (∑ a ∈ others i, row k z a) + row k z i :=
    (sum_erase_add _ _ (mem_univ _)).symm
  rw [he,he x,he y]
  linarith only [h,row_gain hx hy (den_gain hx hy hij) k]

theorem cost_strict (hx : Grid x) (hy : Grid y) (hij : i ≠ j) (hk : k < Fintype.card I)
    (hd : x i*y j ≠ x j*y i) :
    2*cost k (middle x y) < cost k x + cost k y := by
  obtain ⟨s,hs⟩ := choices_exist hk i
  have hr := (term_pos (gm_grid hx hy) i s).trans_le (le_row (gm_grid hx hy) hs)
  have hc : 0 < cross x y i j := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hd)) (by norm_num)
  linarith only [cost_gain hx hy hij k,mul_pos hc hr]

end Stencil
