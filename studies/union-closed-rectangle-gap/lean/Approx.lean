import TableDefs

/-! # The loss of union-closed subfamilies and its unconstrained minimum -/

namespace Rectangle

open Finset

variable {α : Type} [LinearOrder α] {P Q : Finset (Finset α)}
  {w : Finset α → ℕ} {M N : ℕ}

/-- At loss below two section capacities, a nonempty union-closed
subfamily has odd size and loses at least one capacity. -/
theorem closed_loss (h : Table P w M N) (hq : Q ⊆ P) (hn : Q.Nonempty)
    (hc : UC Q) (hl : loss w M N Q < 2 * (N : ℤ)) :
    (N : ℤ) ≤ loss w M N Q ∧ ¬ Even Q.card := by
  unfold loss at hl ⊢
  rw [← Nat.cast_mul] at hl ⊢
  have hsize : Q.card < M := by
    have hsum : (∑ x ∈ Q, w x) ≤ M :=
      (sum_le_sum_of_subset hq).trans h.total
    have hprod : M + 2 * N ≤ N * M := by
      nlinarith [h.cap, h.big]
    by_contra! hlarge
    have := Nat.mul_le_mul_left N hlarge
    omega
  obtain ⟨i, hi⟩ := h.small Q hq hn hsize hc
  let A := Q.filter fun x => i ∈ x
  let B := Q.filter fun x => i ∉ x
  have hA : 2 * (∑ x ∈ A, w x) ≤ M := by
    apply le_trans _ (h.rare i)
    apply Nat.mul_le_mul_left
    exact sum_le_sum_of_subset (filter_subset_filter _ hq)
  have hB : (∑ x ∈ B, w x) ≤ N * B.card := by
    rw [Nat.mul_comm N]
    exact (sum_le_sum (fun x hx => (h.sizes x (hq (mem_filter.mp hx).1)).2)).trans_eq
      (sum_const_nat fun _ _ => rfl)
  have hcard : A.card + B.card = Q.card :=
    card_filter_add_card_filter_not (fun x => i ∈ x)
  have hsum : (∑ x ∈ A, w x) + (∑ x ∈ B, w x) = ∑ x ∈ Q, w x :=
    sum_filter_add_sum_filter_not Q (fun x => i ∈ x) w
  change Q.card < 2 * A.card at hi
  have hmul (t : ℕ) (ht : B.card + B.card + t ≤ Q.card) :
      N * B.card + N * B.card + N * t ≤ N * Q.card := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left N ht
  constructor
  · have hb := hmul 1 (by omega)
    rw [Nat.mul_one] at hb
    omega
  · rintro ⟨k, hk⟩
    have hb := hmul 2 (by omega)
    rw [Nat.mul_two] at hb
    omega

/-- Including exactly the sections above half capacity minimizes loss.
Ties may be included or excluded without changing the value. -/
theorem heavy_min (h : Table P w M N) (hq : Q ⊆ P) :
    loss w M N (heavy P w N) ≤ loss w M N Q := by
  -- The minimization only needs the inclusion of Q in P.
  cases h
  let H := heavy P w N
  let I := Q ∩ H
  have hiQ : I ⊆ Q := inter_subset_left
  have hiH : I ⊆ H := inter_subset_right
  have hh : N * (H \ I).card ≤ 2 * (∑ x ∈ H \ I, w x) := by
    rw [Nat.mul_comm N, two_mul, ← sum_add_distrib]
    refine le_trans (sum_const_nat (s := H \ I) (f := fun _ => N)
      (fun _ _ => rfl)).symm.le ?_
    apply sum_le_sum
    intro x hx
    have hx' : N < 2 * w x := (mem_filter.mp (mem_sdiff.mp hx).1).2
    omega
  have hq' : 2 * (∑ x ∈ Q \ I, w x) ≤ N * (Q \ I).card := by
    rw [Nat.mul_comm N, two_mul, ← sum_add_distrib]
    refine le_trans ?_ (sum_const_nat (s := Q \ I) (f := fun _ => N)
      (fun _ _ => rfl)).le
    apply sum_le_sum
    intro x hx
    obtain ⟨hxQ, hxI⟩ := mem_sdiff.mp hx
    have : ¬ N < 2 * w x := fun hxw =>
      hxI (mem_inter.mpr ⟨hxQ, mem_filter.mpr ⟨hq hxQ, hxw⟩⟩)
    omega
  have hcardQ := congrArg (N * ·) (card_sdiff_add_card_eq_card hiQ)
  have hcardH := congrArg (N * ·) (card_sdiff_add_card_eq_card hiH)
  rw [Nat.mul_add] at hcardQ hcardH
  have hsumQ := sum_sdiff (f := w) hiQ
  have hsumH := sum_sdiff (f := w) hiH
  change loss w M N H ≤ loss w M N Q
  unfold loss
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  omega

end Rectangle
