import Ballot

/-! Exact double counting of all exchanges between two sets of candidates. -/
namespace Approval
open Finset
noncomputable section
variable {C V : Type} [DecidableEq C] [Fintype V]
variable {W U D J B : Finset C} {a : ℕ → ℝ} {A : V → Finset C}

def gain (a : ℕ → ℝ) (W B : Finset C) (i j : C) : ℝ :=
  points a (count (replace W i j) B) - points a (count W B)

theorem gain_eq {i j : C} (hi : i ∈ W) (hj : j ∉ W) :
    gain a W B i j = if j ∈ B then (if i ∈ B then 0 else a (count W B))
    else (if i ∈ B then -a (count W B - 1) else 0) := by
  have he : W.erase i ∩ B = (W ∩ B).erase i := by ext; simp
  have he' : j ∉ (W ∩ B).erase i := by simp [hj]
  unfold gain replace count
  by_cases hj' : j ∈ B
  · rw [insert_inter_of_mem hj', he, card_insert_of_notMem he']
    by_cases hi' : i ∈ B
    · rw [card_erase_add_one (mem_inter.mpr ⟨hi, hi'⟩)]
      simp [hi', hj']
    · simp [hi', hj', points, sum_range_succ]
  · rw [insert_inter_of_notMem hj', he]
    by_cases hi' : i ∈ B
    · have ht := mem_inter.mpr ⟨hi, hi'⟩
      have ht' : points a (W ∩ B).card =
          points a ((W ∩ B).erase i).card + a ((W ∩ B).erase i).card := by
        rw [← card_erase_add_one ht, points, sum_range_succ]; rfl
      rw [ht', card_erase_of_mem ht]
      simp [hi', hj']
    · simp [hi', hj']

theorem sum_choice (D B : Finset C) (p q : ℝ) :
    ∑ i ∈ D, (if i ∈ B then p else q) =
      count D B * p + (D.card - count D B : ℝ) * q := by
  have he (i : C) : (if i ∈ B then p else q) = (if i ∈ B then p - q else 0) + q := by
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_filter, show D.filter (· ∈ B) = D ∩ B by ext; simp,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, count]
  ring

def charge (a : ℕ → ℝ) (s z d t x : ℕ) : ℝ :=
  z * (t - x : ℝ) * a s - (d - z : ℝ) * x * a (s - 1)

theorem ballot_charge (hD : D ⊆ W) (hJ : Disjoint J W) (B : Finset C) :
    ∑ j ∈ J, ∑ i ∈ D, gain a W B i j =
      charge a (count W B) (count J B) J.card D.card (count D B) := by
  have row (j : C) (hj : j ∈ J) :
      ∑ i ∈ D, gain a W B i j =
      if j ∈ B then (D.card - count D B : ℝ) * a (count W B)
      else -count D B * a (count W B - 1) := by
    rw [sum_congr rfl (fun i hi => gain_eq (a := a) (B := B) (hD hi)
      (disjoint_left.mp hJ hj))]
    by_cases h : j ∈ B <;> simp only [h, ite_true, ite_false] <;> rw [sum_choice] <;> ring
  rw [sum_congr rfl row, sum_choice, charge]
  ring

theorem charge_balance (hD : D ⊆ W) (hJ : Disjoint J W) :
    ∑ v, charge a (count W (A v)) (count J (A v)) J.card D.card (count D (A v)) =
      ∑ j ∈ J, ∑ i ∈ D, (score a A (replace W i j) - score a A W) := by
  simp_rw [← ballot_charge hD hJ, score, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  rfl

end
end Approval
