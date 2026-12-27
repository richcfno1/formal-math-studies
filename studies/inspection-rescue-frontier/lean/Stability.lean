import Exchange

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {p ε : ℝ} {s : Search V} {i j k : V}

omit [Fintype V] [LinearOrder V] in
theorem cycle (h : Valid i j k) : Valid j k i := ⟨h.2.2, h.1.symm, h.2.1.symm⟩

theorem across_rows (hp : Interior V p) (hg : Guarantees s p (value V p - ε))
    (h : Valid i j k) : s (last i j k) - s (last j k i) ≤ 4 * tol V p ε := by
  have d : #{i,j,k} < #(univ : Finset V) := by
    rw [card_univ]
    exact lt_of_le_of_lt card_le_three (by have := hp.size; omega)
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card d
  simp at hl
  have x : Valid i k l := ⟨h.2.1, Ne.symm hl.1, Ne.symm hl.2.2⟩
  have y : Valid j k l := ⟨h.2.2, Ne.symm hl.2.1, Ne.symm hl.2.2⟩
  have a := compare_three hg.1 i k l
  have b := compare_three hg.1 j k l
  rw [tri_eq _ _ _ x] at a
  rw [tri_eq _ _ _ y] at b
  linarith [within_row hp hg h x, within_row hp hg y (cycle h),
    within_row hp hg (cycle y) (cycle x),
    within_row hp hg (cycle (cycle y)) (cycle (cycle x))]

theorem triple_stability (hp : Interior V p) (hg : Guarantees s p (value V p - ε))
    (h : Valid i j k) : |s (last i j k) - 1/3| ≤ 8/3 * tol V p ε := by
  have e := compare_three hg.1 i j k
  rw [tri_eq _ _ _ h] at e
  have x : Valid i k j := ⟨h.2.1, h.1, h.2.2.symm⟩
  have a := across_rows hp hg x
  have b := across_rows hp hg (cycle (cycle x))
  rw [last_swap s i k j, last_swap s k j i] at a
  rw [last_swap s j i k, last_swap s i k j] at b
  rw [abs_le]
  constructor <;> linarith [across_rows hp hg h, across_rows hp hg (cycle (cycle h))]

theorem rows_stable (hp : Interior V p) (hg : Guarantees s p (value V p - ε)) (i : V) :
    |row s i - m V * (m V - 1) / 3| ≤ m V * (m V - 1) * (8/3 * tol V p ε) := by
  rw [row, ← total_tri i, div_eq_mul_inv, sum_mul, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [sum_mul, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  by_cases h : Valid i j k
  · rw [tri_eq _ _ _ h, one_mul, one_mul, ← one_div]
    exact triple_stability hp hg h
  simp [(zero_case s i j k h).1, (zero_case s i j k h).2]

theorem rank_stability (hp : Interior V p) (he : 0 ≤ ε)
    (hg : Guarantees s p (value V p - ε)) (i : V) :
    p * |rank s i - m V / 2| ≤ m V * ε + u V p * (8/3 * tol V p ε) := by
  have a := hg.2 i _ (base_attack hp i)
  have b := excess hp hg i
  have z := weights hp
  have d := mul_le_mul_of_nonneg_left (rows_stable hp hg i) z.2.1.le
  rw [← mul_assoc, z.2.2.2.2.1, ← abs_of_pos z.2.1, ← abs_mul, abs_le] at d
  have f : (Fintype.card V : ℝ) = m V + 1 := by unfold m; ring
  have e : ε ≤ m V * ε := by nlinarith [hp.large]
  rw [base_pay hg.1 hp i, value] at a b
  rw [f] at b
  have w := z.2.2.2.2.1
  have g : m V * p = u V p + 1 := by unfold u; ring
  rw [← abs_of_pos hp.positive, ← abs_mul, abs_le, abs_of_pos hp.positive]
  constructor <;> linarith

theorem necessary (hp : Interior V p) (hg : Guarantees s p (value V p)) : Balanced s := by
  have f : Guarantees s p (value V p - 0) := by simpa
  constructor
  · intro i
    have l := rank_stability hp le_rfl f i
    simp only [tol, mul_zero, zero_div, add_zero] at l
    have w := nonpos_of_mul_nonpos_right l hp.positive
    exact sub_eq_zero.mp (abs_nonpos_iff.mp w)
  intro i j k h
  have l := triple_stability hp f h
  simp only [tol, mul_zero, zero_div] at l
  exact sub_eq_zero.mp (abs_nonpos_iff.mp l)

end Rescue
