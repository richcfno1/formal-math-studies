import SlopeDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum

/-! Balanced permutations. Adapted from the companion workspace's dual/Shuffle. -/
namespace Slope
open Finset Equiv
variable {I : Type} [DecidableEq I] [Fintype I]
set_option maxHeartbeats 1200000

noncomputable def score (h : I → ℝ) (i : I) := ∑ σ : Perm I, h (σ i)

theorem score_eq (h : I → ℝ) (i j : I) : score h i = score h j := by
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ (fun σ => ?_)
  change h (σ i) = h (σ (Equiv.swap i j j))
  rw [Equiv.swap_apply_right]

theorem summed (h : I → ℝ) (i : I) :
    (Fintype.card I : ℝ) * score h i =
      Fintype.card (Perm I) * ∑ j, h j := by
  calc
    _ = ∑ _ : I, score h i := by simp
    _ = ∑ j : I, score h j := sum_congr rfl (fun j _ => score_eq _ _ _)
    _ = _ := by
      unfold score
      rw [sum_comm]
      simp [Equiv.sum_comp]

theorem score_pos (h : I → ℝ) (ph : 0 < ∑ i, h i) (i : I) : 0 < score h i := by
  have p : (0:ℝ) < Fintype.card (Perm I) := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! bad
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)) bad
  rw [summed] at this
  exact (not_lt_of_ge this) (mul_pos p ph)

theorem pair_lt (h : I → ℝ) (H : I → I → ℝ) (diag : ∀ i, H i i = h i)
    (gap : ∑ i, ∑ j, H i j < (Fintype.card I : ℝ) * ∑ i, h i)
    (i j : I) (ne : i ≠ j) : (∑ σ : Perm I, H (σ i) (σ j)) < score h i := by
  let a := ∑ σ : Perm I, H (σ i) (σ j)
  let b := score h i
  have same (l : I) (hl : l ∈ univ.erase i) :
      (∑ σ : Perm I, H (σ i) (σ l)) = a := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j l)) _ _ (fun σ => ?_)
    change H (σ i) (σ l) = H (σ (Equiv.swap j l i)) (σ (Equiv.swap j l j))
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ne (mem_erase.mp hl).1.symm]
  let s := fun i => ∑ j, H i j
  have eq : score s i = b + ((univ.erase i).card : ℝ)*a := by
    change (∑ σ : Perm I, ∑ l, H (σ i) l) = _
    calc
      _ = ∑ σ : Perm I, ∑ l, H (σ i) (σ l) :=
        sum_congr rfl (fun σ _ => (Equiv.sum_comp σ (H (σ i))).symm)
      _ = _ := by
        rw [sum_comm,← add_sum_erase _ _ (mem_univ i),sum_congr (s₂ := univ.erase i)
          (f := fun l => ∑ σ : Perm I, H (σ i) (σ l)) (g := fun _ => a) rfl same]
        simp [diag,b,score]
  have sz : (1:ℝ) + ((univ.erase i).card : ℝ) = Fintype.card I := by
    exact_mod_cast (show 1 + (univ.erase i).card = Fintype.card I by
      rw [add_comm,card_erase_add_one (mem_univ i),card_univ])
  have p : (0:ℝ) < Fintype.card (Perm I) := Nat.cast_pos.mpr Fintype.card_pos
  have gt := mul_lt_mul_of_pos_left gap p
  have w := summed h i
  rw [mul_left_comm (Fintype.card (Perm I) : ℝ) (Fintype.card I : ℝ),← w] at gt
  have d := summed s i
  rw [eq] at d
  change (Fintype.card (Perm I) : ℝ) * ∑ j, s j < _ at gt
  rw [← d] at gt
  by_contra! bad
  have l : (Fintype.card I : ℝ)*b ≤ b + ((univ.erase i).card : ℝ)*a := by
    rw [← sz,add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bad (by positivity))
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _))) gt

end Slope
