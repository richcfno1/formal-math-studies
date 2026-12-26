import Gaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Concrete checks of strict thresholds, including a minimum outside
the radius of full feasibility. -/
noncomputable section
namespace Prony
namespace Example

def nodes : Fin 2 → ℝ := ![1, 3]
def data (k : ℕ) : ℝ := 1 + 3^k

theorem rule : Rule 0 4 data nodes (fun _ => 1) := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | norm_num [nodes]
  · intro i; fin_cases i <;> norm_num [nodes]
  · intro i; fin_cases i <;> norm_num [nodes]
  · intro i; norm_num
  · intro k _
    simp [data, Fin.sum_univ_two, nodes]

theorem cardinals : outside nodes 0 1 = 2 ∧ outside nodes 1 1 = -1 := by
  have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  norm_num [outside, cardPoly, h₀, h₁, nodes]

theorem formula (z : ℝ) : response nodes (fun _ => 1) 1 z =
    (1 + z) * (4 / (1 - z) + 1 / (3 - z)) := by
  rw [response, kernel, Fin.sum_univ_two, cardinals.1, cardinals.2]
  norm_num [nodes]

theorem radius {e : ℝ} (he : 0 ≤ e) :
    Robust 2 0 4 data (budget e 1) ↔ e < 3 / 35 := by
  rw [exact_radius (by decide) le_rfl (by norm_num) rule he (by norm_num)]
  unfold kernel
  rw [Fin.sum_univ_two, Fin.sum_univ_two, cardinals.1, cardinals.2]
  norm_num [nodes]
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

theorem beyond_radius :
    Best 2 0 4 data (fun _ => 1) (14 / 5) (9 / 95) ∧
      ¬ Robust 2 0 4 data (budget (9 / 95) 1) := by
  have hd : ∀ i, nodes i ≠ 14 / 5 := by intro i; fin_cases i <;> norm_num [nodes]
  have h := attainment (by decide) le_rfl rule (show (0:ℝ) ≤ 1 by norm_num) hd (e := 9/95)
  norm_num [formula] at h
  exact ⟨h, by rw [radius (by norm_num)]; norm_num⟩

theorem cancellation (e : ℝ) : ¬ Best 2 0 4 data (fun _ => 1) (13 / 5) e := by
  have hd : ∀ i, nodes i ≠ 13 / 5 := by intro i; fin_cases i <;> norm_num [nodes]
  have h := attainment (by decide) le_rfl rule (show (0:ℝ) ≤ 1 by norm_num) hd (e := e)
  norm_num [formula] at h
  exact h

theorem window {z : ℝ} (hz : z ∈ Set.Ioo (1:ℝ) 3) :
    (∃ e : ℝ, 0 ≤ e ∧ Hit 2 0 4 data (budget e 1) z) ∧
      ((¬ ∃ e, Best 2 0 4 data (fun _ => 1) z e) ↔ z ∈ Set.Icc (9/5 : ℝ) (19/7)) := by
  have hf := reachable (by decide : 0 < 2)
    (show z ∈ Set.Ioo (0:ℝ) 4 from ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    (show (0:ℝ) < 1 by norm_num) (m := data)
  have hg := no_best_iff (i := 0) (j := 1) le_rfl rule (show (0:ℝ) ≤ 1 by norm_num)
    (by decide) (l := 9/5) (r := 19/7) (by norm_num [nodes]) (by norm_num [nodes])
    (by norm_num [formula]) (by norm_num [formula]) (z := z) hz
  exact ⟨hf, by simpa using hg⟩

end Example
end Prony
