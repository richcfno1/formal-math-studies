import Charge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Assigning the change of weight on each edge to the flags it loses -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

def fee (L : Finset α) (j : α) : ℝ :=
  if j ∈ L then 1 + (if ∃ k ∈ L, j < k then 1 else 0) else 0

def pay (C : Finset α → Finset α) (s : Finset α) (j : α) : ℝ :=
  ∑ i ∈ s, fee (loss C s i) j

omit [Fintype α] in
theorem fee_nn (L : Finset α) (j : α) : 0 ≤ fee L j := by
  unfold fee
  split_ifs <;> norm_num

omit [Fintype α] in
theorem fee_one {L : Finset α} {j : α} (hj : j ∈ L) : 1 ≤ fee L j := by
  rw [fee, ite_eq_left hj]
  split <;> norm_num

omit [Fintype α] in
theorem fee_two {L : Finset α} {j : α} (hj : j ∈ L) (hl : ∃ k ∈ L, j < k) :
    fee L j = 2 := by
  rw [fee, ite_eq_left hj, ite_eq_left hl]
  norm_num

theorem pay_nn (C : Finset α → Finset α) (s : Finset α) (j : α) : 0 ≤ pay C s j :=
  sum_nonneg fun _ _ => fee_nn _ _

theorem pay_edge {s : Finset α} {i : α} (hi : i ∈ s) (j : α) :
    fee (loss C s i) j ≤ pay C s j :=
  single_le_sum (f := fun k => fee (loss C s k) j) (fun _ _ => fee_nn _ _) hi

theorem twice_le_pow (n : ℕ) : 2 * (n : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      rw [pow_succ]
      push_cast at *
      linarith [Nat.cast_nonneg (α := ℝ) n]

theorem total_fee (L : Finset α) : (∑ j : α, fee L j) + 1 ≤ 2 ^ L.card := by
  have eq : (∑ j : α, fee L j) = ∑ j ∈ L, fee L j := by
    symm
    exact sum_subset (subset_univ _) fun j _ hj => by simp [fee, hj]
  rw [eq]
  rcases L.eq_empty_or_nonempty with he | hn
  · simp [he]
  let m := L.max' hn
  have hm : m ∈ L := max'_mem _ _
  have top : ¬ ∃ k ∈ L, m < k := by
    rintro ⟨k,hk,e⟩
    exact (le_max' L k hk).not_gt e
  have rest : (∑ j ∈ L.erase m, fee L j) ≤ ∑ _j ∈ L.erase m, (2 : ℝ) := by
    apply sum_le_sum
    intro j _
    unfold fee
    split_ifs <;> norm_num
  have hc := card_erase_add_one hm
  have hd : ((L.erase m).card : ℝ) + 1 = L.card := by exact_mod_cast hc
  rw [sum_const, nsmul_eq_mul] at rest
  rw [← add_sum_erase _ (fee L) hm, show fee L m = 1 by simp [fee, hm, top]]
  linarith [twice_le_pow L.card]

theorem weight_ratio (h : ClosedMap C) (s : Finset α) (i : α) :
    wt C s * 2^(loss C s i).card = wt C (s.erase i) := by
  have hc : (flags C s).card = (loss C s i).card + (flags C (s.erase i)).card :=
    (card_sdiff_add_card_eq_card (flag_mono h (erase_subset i s))).symm
  rw [wt, wt, hc, pow_add, mul_comm (2^(loss C s i).card : ℝ), ← div_div,
    div_mul_cancel₀ _ (by positivity)]

theorem delete_budget (h : ClosedMap C) (s : Finset α) (i : α) :
    (∑ j : α, wt C s * fee (loss C s i) j) ≤ wt C (s.erase i) - wt C s := by
  have h₁ := mul_le_mul_of_nonneg_left (total_fee (loss C s i)) (weight_pos C s).le
  rw [weight_ratio h, mul_add, mul_one] at h₁
  rw [← mul_sum]
  linarith
variable {a : Finset α → ℝ}

def Decreasing (a : Finset α → ℝ) : Prop :=
  (∀ s, 0 ≤ a s) ∧ (∀ s t, s ⊆ t → a t ≤ a s)

theorem mass_nn (C : Finset α → Finset α) (ha : Decreasing a) (s : Finset α) :
    0 ≤ mass C a s := mul_nonneg (weight_pos C s).le (ha.1 _)

theorem mass_anti (h : ClosedMap C) (ha : Decreasing a) (s t : Finset α) (hs : s ⊆ t) :
    mass C a t ≤ mass C a s :=
  mul_le_mul (weight_anti h s t hs) (ha.2 _ _ (h.2.1 _ _ hs)) (ha.1 _) (weight_pos C s).le

theorem insert_mass (h : ClosedMap C) (a : Finset α → ℝ) {j : α} {t : Finset α}
    (ht : t ∈ event C j) : a (C (insert j t)) = a (C t) := by
  apply congrArg
  have sub : insert j t ⊆ C t := insert_subset (mem_filter.mp ht).2 (h.1 t)
  exact Subset.antisymm (by simpa only [h.2.2 t] using h.2.1 _ _ sub)
    (h.2.1 _ _ (subset_insert _ _))

theorem mass_budget (h : ClosedMap C) (ha : Decreasing a) (s : Finset α) (i : α) :
    (∑ j : α, mass C a s * fee (loss C s i) j) ≤ mass C a (s.erase i) - mass C a s := by
  have hl := mul_le_mul_of_nonneg_right (delete_budget h s i) (ha.1 (C s))
  have hd := mul_le_mul_of_nonneg_left (ha.2 _ _ (h.2.1 _ _ (erase_subset i s)))
    (weight_pos C (s.erase i)).le
  rw [← mul_sum] at hl
  rw [← mul_sum, mass, mass]
  linarith only [hl,hd]

end
end Trigger
