import Odds
import Bypass
import KemenyRatio
import Reach
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The two orientations of a triangle can attain the odds bound simultaneously. -/

namespace Kemeny
open Finset
noncomputable section

def forward : Fin 3 → Fin 3 := ![1, 2, 0]
def backward : Fin 3 → Fin 3 := ![2, 0, 1]

/-- The clockwise transition probabilities are `p`, `1 - p` and `1/2`. -/
def triangle (p : ℝ) : Fin 3 → Fin 3 → ℝ :=
  !![0, p, 1-p; p, 0, 1-p; 1/2, 1/2, 0]

variable {p : ℝ}

theorem triangle_law (h0 : 0 < p) (h1 : p < 1) : Law (triangle p) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [triangle] <;> linarith
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_three, triangle]

theorem tour_three {f : Fin 3 → Fin 3} (hf : Tour f) : f = forward ∨ f = backward := by
  have hu : ∀ x y z : Fin 3, x ≠ 0 → y ≠ 1 → z ≠ 2 → x ≠ y → y ≠ z → z ≠ x →
      (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) := by decide
  have hn (i : Fin 3) : f i ≠ i := fun e => bypass_ne hf i (by decide) (congrArg f e)
  have hi := hf.bijective.1
  rcases hu _ _ _ (hn 0) (hn 1) (hn 2) (hi.ne (by decide)) (hi.ne (by decide))
    (hi.ne (by decide)) with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · left
    funext i
    fin_cases i <;> simp [a,b,c,forward]
  · right
    funext i
    fin_cases i <;> simp [a,b,c,backward]

theorem triangle_support (h0 : 0 < p) (h1 : p < 1) :
    supported (triangle p) = {forward, backward} := by
  have hT (f : Fin 3 → Fin 3) (h : ∀ i j, ∃ k : Fin 3, f^[k.val] i = j) : Tour f := by
    refine tour_iff_iterate.mpr fun i j => ?_
    obtain ⟨k, hk⟩ := h i j
    exact ⟨k.val, hk⟩
  ext f
  rw [mem_supported, mem_insert, mem_singleton]
  constructor
  · exact fun hf => tour_three hf.1
  · have hq : 0 < 1 - p := sub_pos.mpr h1
    rintro (rfl | rfl)
    · refine ⟨hT _ (by decide), ?_⟩
      norm_num [wt, Fin.prod_univ_three, triangle, forward]
      exact mul_pos h0 hq
    · refine ⟨hT _ (by decide), ?_⟩
      norm_num [wt, Fin.prod_univ_three, triangle, backward]
      exact mul_pos hq h0

theorem triangle_masses (h0 : 0 < p) (h1 : p < 1) :
    oneMass (triangle p) = 2 + p * (1 - p) ∧ twoMass (triangle p) = 6 := by
  have hp := triangle_law h0 h1
  rw [one_mass_coeff hp, two_mass_coeff hp, forest_one, forest_two]
  constructor <;> norm_num [Fin.sum_univ_three, Matrix.det_fin_three, cut,
    Matrix.one_apply, triangle]
  ring

/-- Each supported tour is optimal. In particular the exceptional dimension
has a continuum of nondeterministic equality examples with two orientations. -/
theorem triangle_sharp (h0 : 0 < p) (h1 : p < 1) :
    Law (triangle p) ∧ 0 < oneMass (triangle p) ∧
    0 < excess (triangle p) ∧ excess (triangle p) < 1 ∧
    (supported (triangle p)).card = 2 ∧
    ∀ f ∈ supported (triangle p), odds (triangle p) f * price 3 (excess (triangle p)) =
      3 * excess (triangle p) := by
  have hq : 0 < 1 - p := sub_pos.mpr h1
  have hh := mul_pos h0 hq
  have hden : 0 < 2 + p * (1 - p) := by linarith
  obtain ⟨ha, hb⟩ := triangle_masses h0 h1
  have he : excess (triangle p) = 6 / (2 + p * (1 - p)) - 2 := by
    norm_num [excess, ha, hb]
  refine ⟨triangle_law h0 h1, ha.symm ▸ hden, ?_, ?_, ?_, ?_⟩
  · rw [he, sub_pos, lt_div_iff₀ hden]
    linarith [sq_nonneg (2 * p - 1)]
  · rw [he, sub_lt_iff_lt_add, div_lt_iff₀ hden]
    linarith
  · have hne : forward ≠ backward := fun h =>
      (show (1 : Fin 3) ≠ 2 by decide) (congrFun h 0)
    simp [triangle_support h0 h1, hne]
  · rw [triangle_support h0 h1]
    intro f hf
    rw [he]
    rcases mem_insert.mp hf with rfl | hf
    · norm_num [odds, Fin.sum_univ_three, triangle, forward, price]
      field_simp
      ring
    · obtain rfl := mem_singleton.mp hf
      norm_num [odds, Fin.sum_univ_three, triangle, backward, price]
      field_simp
      ring

end
end Kemeny
