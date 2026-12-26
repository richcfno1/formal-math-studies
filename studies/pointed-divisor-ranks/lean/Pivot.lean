import PacketDuality
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Removing one packet while retaining the freedom to exchange its position
with that of a cheapest first packet.
-/

namespace Bundle
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def fee (m c b : ℤ) : ℤ := max 0 (m * (b - 1) + c)

def bill (m : ℤ) (c b : V → ℤ) : ℤ := ∑ j, fee m (c j) (b j)

def unitAt (i : V) (j : V) : ℤ := if j = i then 1 else 0

theorem unit_sum (i : V) : ∑ j, unitAt i j = 1 := by
  simp [unitAt]

omit [Fintype V] in
theorem unit_remove_nonneg {b : V → ℤ} {i : V}
    (hb : ∀ j, 0 ≤ b j) (hi : 1 ≤ b i) : ∀ j, 0 ≤ (b - unitAt i) j := by
  intro j
  by_cases h : j = i
  · subst j
    simp [unitAt, hi]
  · simp [unitAt, h, hb j]

/-- Every removal saves at least the first fee at that vertex. -/
theorem bill_remove {m : ℤ} {c b : V → ℤ} {i : V}
    (hc : ∀ j, 1 ≤ c j ∧ c j ≤ m) (hi : 1 ≤ b i) :
    bill m c (b - unitAt i) + c i ≤ bill m c b := by
  have hs : ∑ j, unitAt i j * c i = c i := by rw [← sum_mul, unit_sum, one_mul]
  unfold bill
  conv_lhs => rhs; rw [← hs]
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j = i
  · subst j
    have hci := hc i
    have hpos : 0 ≤ m * (b i - 1) + c i := by nlinarith
    simp only [unitAt, ite_true, Pi.sub_apply, one_mul, fee, max_eq_right hpos]
    rw [add_le_add_iff_right, max_le_iff]
    constructor <;> nlinarith
  · simp [unitAt, h]

theorem bill_remove_lt {m : ℤ} {c b : V → ℤ} {i : V}
    (hc : ∀ j, 1 ≤ c j ∧ c j ≤ m) (hi : 1 ≤ b i) :
    bill m c (b - unitAt i) < bill m c b :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one (hc i).1))
    (bill_remove hc hi)

/-- At an empty vertex the insertion cost is exactly the first fee. -/
theorem bill_insert_empty {m : ℤ} {c b : V → ℤ} {i : V}
    (hc : ∀ j, 1 ≤ c j ∧ c j ≤ m) (hi : b i = 0) :
    bill m c (b + unitAt i) = bill m c b + c i := by
  have hs : ∑ j, unitAt i j * c i = c i := by rw [← sum_mul, unit_sum, one_mul]
  unfold bill
  conv_rhs => rhs; rw [← hs]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    have hci := hc i
    simp [unitAt, hi, fee]
    omega
  · simp [unitAt, h]

/-- Two cheaper allocations with the same size, differing by a single transfer.
When the cheapest vertex is empty we fund its first packet through a second
removal, possibly from the same vertex as the first. -/
theorem pivot {m : ℤ} {c b : V → ℤ} {i w : V}
    (hc : ∀ j, 1 ≤ c j ∧ c j ≤ m) (hw : ∀ j, c w ≤ c j)
    (hb : ∀ j, 0 ≤ b j) (hi : 1 ≤ b i) (hp : 2 ≤ ∑ j, b j) :
    ∃ a : V → ℤ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = (∑ j, b j) - 1 ∧
      bill m c a < bill m c b ∧ bill m c (a + unitAt i - unitAt w) < bill m c b ∧
      (∀ j, 0 ≤ (a + unitAt i - unitAt w) j) := by
  have hbi := unit_remove_nonneg hb hi
  have hsi : ∑ j, (b - unitAt i) j = (∑ j, b j) - 1 := by
    simp only [Pi.sub_apply, sum_sub_distrib, unit_sum]
  have hsave : bill m c (b - unitAt i) < bill m c b := bill_remove_lt hc hi
  by_cases h : 1 ≤ b w
  · refine ⟨b - unitAt i, hbi, hsi, hsave, ?_⟩
    rw [sub_add_cancel]
    exact ⟨bill_remove_lt hc h, unit_remove_nonneg hb h⟩
  · obtain ⟨j, hj⟩ : ∃ j, 1 ≤ (b - unitAt i) j := by
      by_contra! hbad
      have hnp : (∑ j, (b - unitAt i) j) ≤ 0 :=
        sum_nonpos fun j _ => by have := hbad j; omega
      omega
    have hj' : 1 ≤ b j := by
      simp only [Pi.sub_apply, unitAt] at hj
      split at hj <;> omega
    let x := b - unitAt i - unitAt j
    have hx : ∀ v, 0 ≤ x v := unit_remove_nonneg hbi hj
    have hxw : x w = 0 := by
      have := hx w
      simp only [x, Pi.sub_apply, unitAt] at this ⊢
      split_ifs at this ⊢ <;> omega
    have he : x + unitAt w + unitAt i - unitAt w = b - unitAt j := by
      funext v
      simp only [x, Pi.sub_apply, Pi.add_apply]
      omega
    refine ⟨x + unitAt w, ?_, ?_, ?_, ?_⟩
    · intro v
      have := hx v
      simp only [Pi.add_apply, unitAt]
      split <;> omega
    · simp only [x, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib, unit_sum]
      omega
    · rw [bill_insert_empty hc hxw]
      have hle : bill m c x + c j ≤ bill m c (b - unitAt i) := bill_remove hc hj
      have := hw j
      omega
    · rw [he]
      exact ⟨bill_remove_lt hc hj', unit_remove_nonneg hb hj'⟩

end Bundle
