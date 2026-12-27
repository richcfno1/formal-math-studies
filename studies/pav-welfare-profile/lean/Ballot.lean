import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite approval elections. Marginals are indexed from zero. -/
namespace Approval
open Finset
noncomputable section

variable {C V : Type} [DecidableEq C] [Fintype V]

def Regular (a : ℕ → ℝ) : Prop := a 0 = 1 ∧ (∀ n, 0 ≤ a n) ∧ Antitone a

def points (a : ℕ → ℝ) (s : ℕ) : ℝ := ∑ i ∈ range s, a i

def harm (s : ℕ) : ℝ := 1 / (s + 1 : ℝ)

def count (W B : Finset C) : ℕ := (W ∩ B).card

def score (a : ℕ → ℝ) (A : V → Finset C) (W : Finset C) : ℝ :=
  ∑ v, points a (count W (A v))

def welfare (A : V → Finset C) (W : Finset C) : ℝ := ∑ v, (count W (A v) : ℝ)

def Winner (a : ℕ → ℝ) (A : V → Finset C) (W : Finset C) : Prop :=
  ∀ T : Finset C, T.card = W.card → score a A T ≤ score a A W

def Efficient (A : V → Finset C) (U : Finset C) : Prop :=
  ∀ T : Finset C, T.card = U.card → welfare A T ≤ welfare A U

def replace (W : Finset C) (i j : C) := insert j (W.erase i)

def Stable (a : ℕ → ℝ) (A : V → Finset C) (W : Finset C) : Prop :=
  ∀ i ∈ W, ∀ j ∉ W, score a A (replace W i j) ≤ score a A W

theorem Winner.stable {a : ℕ → ℝ} {A : V → Finset C} {W : Finset C}
    (hw : Winner a A W) : Stable a A W := by
  intro i hi j hj
  apply hw
  rw [replace, card_insert_of_notMem (by simp [hj]), card_erase_add_one hi]

theorem harm_regular : Regular harm := by
  refine ⟨by simp [harm], fun n => ?_, ?_⟩
  · exact div_nonneg zero_le_one (by positivity)
  intro i j h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem count_le (W B : Finset C) : count W B ≤ W.card :=
  card_le_card inter_subset_left

theorem count_add {S T : Finset C} (h : Disjoint S T) (B : Finset C) :
    count (S ∪ T) B = count S B + count T B := by
  rw [count, union_inter_distrib_right, card_union_of_disjoint
    (h.mono inter_subset_left inter_subset_left)]
  rfl

theorem count_split {W U : Finset C} (B : Finset C) :
    count W B = count (W \ U) B + count (W ∩ U) B := by
  rw [← count_add (disjoint_sdiff_inter _ _), sdiff_union_inter]

theorem welfare_nonneg (A : V → Finset C) (W : Finset C) : 0 ≤ welfare A W :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

end
end Approval
