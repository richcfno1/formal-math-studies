import FilterSequence

open Finset
namespace GraphBell
noncomputable section

theorem up {z c : ℝ} {u : ℝ} (hz : |z| ≤ 3) (hc : |c| ≤ u) (d : ℝ) :
    |z*c + d| ≤ 3*u + |d| := by
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  exact add_le_add_left (mul_le_mul hz hc (abs_nonneg _) (by norm_num)) _

theorem mass {z : ℝ} (hz : |z| ≤ 3) : (∑ i : Fin 8, |C z i|) ≤ 5490 := by
  have h7 : |C z 7| ≤ 1 := by norm_num [C]
  have h6 : |C z 6| ≤ 4 := by
    rw [show C z 6 = z*C z 7 + (-1) by norm_num [C]; ring]
    exact (up hz h7 _).trans (by norm_num)
  have h5 : |C z 5| ≤ 14 := by
    rw [show C z 5 = z*C z 6 + (-2) by norm_num [C]; ring]
    exact (up hz h6 _).trans (by norm_num)
  have h4 : |C z 4| ≤ 43 := by
    rw [show C z 4 = z*C z 5 + (-1) by norm_num [C]; ring]
    exact (up hz h5 _).trans (by norm_num)
  have h3 : |C z 3| ≤ 134 := by
    rw [show C z 3 = z*C z 4 + (-5) by norm_num [C]; ring]
    exact (up hz h4 _).trans (by norm_num)
  have h2 : |C z 2| ≤ 407 := by
    rw [show C z 2 = z*C z 3 + (-5) by norm_num [C]; ring]
    exact (up hz h3 _).trans (by norm_num)
  have h1 : |C z 1| ≤ 1221 := by
    rw [show C z 1 = z*C z 2 + (0) by norm_num [C]; ring]
    exact (up hz h2 _).trans (by norm_num)
  have h0 : |C z 0| ≤ 3666 := by
    rw [show C z 0 = z*C z 1 + (3) by norm_num [C]; ring]
    exact (up hz h1 _).trans (by norm_num)
  rw [Fin.sum_univ_eight]
  linarith

theorem filterBound (b : ℕ → ℝ) {n : ℕ} {z E : ℝ} (hz : |z| ≤ 3) (he : 0 ≤ E)
    (hb : ∀ i : Fin 8, |b (n+i.val)| ≤ E) :
    |F z b n| ≤ 5490 * E := by
  unfold F
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass hz) he)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

end
end GraphBell
