import Moment
import Tail
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section
namespace TwelveColumnBound

variable {I A : Type} [Fintype I] [Fintype A]

/-- Second moment of the half-disagreement frequencies of two independently drawn
columns. The mean is computed directly from the first two moments of the row score. -/
theorem column_bound {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {v : A → ℝ} (hv : ∀ a, 0 ≤ v a) (sv : ∑ a, v a = 1)
    (X : A → I → Bool) {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i j, dist v X i j ≤ D) :
    let μ := avg v (fun a => score w (X a)) - avg v (fun a => score w (X a) ^ 2)
    pair w (fun i j => dist v X i j ^ 2) ≤
      D * μ - max 0 (D - 1 / 3) * max 0 (μ - D / 2) := by
  have symm : ∀ i j, dist v X i j = dist v X j i := by
    intro i j
    simp only [dist, cut, eq_comm]
  have range : ∀ i j, dist v X i j ∈ Set.Icc (0 : ℝ) D := by
    intro i j
    refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (hv a) ?_), hd i j⟩
    dsimp only [cut]
    split <;> norm_num
  rw [← mean_dist hs v X]
  exact moment_bound hw hs _ symm (dist_tri hv sv X) hD range

/-- Common improvement available at either endpoint of a distance interval.
The error radius is arbitrary, so the statement applies to the thousandth mesh. -/
theorem box_bound {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {v : A → ℝ} (hv : ∀ a, 0 ≤ v a) (sv : ∑ a, v a = 1)
    (X : A → I → Bool) {D d δ p W : ℝ} (hD : 0 ≤ D) (hd : ∀ i j, dist v X i j ≤ D)
    (lo : d - δ ≤ D) (hi : D ≤ d + δ)
    (hp : p ≤ avg v (fun a => score w (X a))) (hW : avg v (fun a => score w (X a) ^ 2) ≤ W) :
    pair w (fun i j => dist v X i j ^ 2) + max 0 (d - δ - 1 / 3) * max 0 (p - W - (d + δ) / 2) ≤
      D * pair w (dist v X) := by
  have h := column_bound hw hs hv sv X hD hd
  dsimp only at h
  rw [mean_dist hs v X]
  apply add_le_of_le_sub_right
  refine h.trans (sub_le_sub_left ?_ _)
  exact mul_le_mul (max_le_max le_rfl (by linarith)) (max_le_max le_rfl (by linarith))
    (le_max_left _ _) (le_max_left _ _)

/-- Five two-element rows of a four-column table, omitting the final pair. -/
def sample : Fin 5 → Fin 4 → Bool := ![![true,true,false,false], ![true,false,true,false],
  ![true,false,false,true], ![false,true,true,false], ![false,true,false,true]]

theorem sample_values :
    let w := fun _ : Fin 4 => (1 / 4 : ℝ)
    let v := fun _ : Fin 5 => (1 / 5 : ℝ)
    (∑ i, w i) = 1 ∧ (∑ a, v a) = 1 ∧ (∀ i j, dist v sample i j ≤ 2 / 5) ∧
    dist v sample 0 1 = 2 / 5 ∧ pair w (dist v sample) = 1 / 4 ∧
    pair w (fun i j => dist v sample i j ^ 2) = 17 / 200 ∧
    max (0 : ℝ) (2 / 5 - 1 / 3) * max 0 (1 / 4 - (2 / 5) / 2) = 1 / 300 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dist, sample, avg, cut, Fin.sum_univ_succ]
  · norm_num [pair, avg, dist, sample, cut, Fin.sum_univ_succ, max_def]

end TwelveColumnBound
