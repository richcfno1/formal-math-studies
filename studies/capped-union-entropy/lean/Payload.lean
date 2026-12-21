import Systems
import OddMasks

/-!
# Carrying a union-closed family across layers

The local variable on a block indexed by (i,U) ranges over F when
the layer T contains i and fits inside the mask U. A mask of the
wrong size is inert. For a mask of size s+1, a layer leaving the
mask takes the whole block. The remaining blocks are empty.
-/

namespace Capped
open Finset

namespace Payload

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def cell (F : Family I) (s : ℕ) (T : Finset J) (p : J × Finset J) : Family I :=
  if p.2.card = s+1 then
    if T ⊆ p.2 then
      if p.1 ∈ T then F else {∅}
    else {univ}
  else {∅}

def rows (F : Family I) (s : ℕ) (T : Finset J) : Family ((J × Finset J) × I) :=
  box (cell F s T)

omit [DecidableEq I] in
theorem cell_card (F : Family I) (s : ℕ) (T : Finset J) (p : J × Finset J) :
    (cell F s T p).card = if p ∈ free s T then F.card else 1 := by
  rcases p with ⟨i,U⟩
  by_cases h : U.card = s+1
  · by_cases ht : T ⊆ U
    · by_cases hi : i ∈ T <;> simp [cell,free,h,ht,hi]
    · simp [cell,free,h,ht]
  · simp [cell,free,h]

theorem rows_card (F : Family I) (s : ℕ) (T : Finset J) :
    (rows F s T).card = F.card ^ (free s T).card := by
  rw [rows, box_card]
  simp only [cell_card]
  rw [prod_ite_mem,univ_inter,prod_const]

theorem rows_single (F : Family I) (s : ℕ) (hr : Fintype.card J = 2*s+1) (j : J) :
    (rows F s {j}).card = F.card ^ (2*s).choose s := by
  rw [rows_card,free_single s hr]

omit [Fintype J] in
theorem cell_closed (F : Family I) (hc : Closed F) (s : ℕ)
    (T V : Finset J) (p : J × Finset J)
    {x y : Finset I} (hx : x ∈ cell F s T p) (hy : y ∈ cell F s V p) :
    x ∪ y ∈ cell F s (T ∪ V) p := by
  by_cases h : p.2.card = s+1
  · by_cases ht : T ⊆ p.2
    · by_cases hv : V ⊆ p.2
      · by_cases hi : p.1 ∈ T <;> by_cases hj : p.1 ∈ V <;>
          simp [cell,h,ht,hv,hi,hj,union_subset_iff] at hx hy ⊢
        · exact hc x hx y hy
        · simpa [hy] using hx
        · simpa [hx] using hy
        · simp [hx,hy]
      · simp [cell,h,hv] at hy
        simp [cell,h,hv,union_subset_iff,hy]
    · simp [cell,h,ht] at hx
      simp [cell,h,ht,union_subset_iff,hx]
  · simp [cell,h] at hx hy
    simp [cell,h,hx,hy]

theorem rows_closed (F : Family I) (hc : Closed F) (s : ℕ)
    (T V : Finset J) (x : Finset ((J × Finset J) × I)) (hx : x ∈ rows F s T)
    (y : Finset ((J × Finset J) × I)) (hy : y ∈ rows F s V) :
    x ∪ y ∈ rows F s (T ∪ V) := by
  apply (mem_box _ _).mpr
  intro p
  rw [part_union]
  exact cell_closed F hc s T V p ((mem_box _ _).mp hx p) ((mem_box _ _).mp hy p)

theorem unused (F : Family I) (s : ℕ) (j : J) (p : J × Finset J) (x : I)
    (h : cell F s {j} p = {∅}) : deg (rows F s {j}) (p,x) = 0 := by
  have hh := box_deg (cell F s {j}) p x
  rw [h] at hh
  have h₀ : deg ({∅} : Family I) x = 0 := by simp [deg]
  simpa only [rows, card_singleton, mul_one, h₀, zero_mul] using hh

theorem row_deg_le (F : Family I) (s : ℕ) (hr : Fintype.card J = 2*s+1)
    (i j : J) (U : Finset J) (hu : U.card = s+1) (x : I) :
    deg (rows F s {j}) ((i,U),x) * F.card ≤
      (if j ∈ Uᶜ then F.card ^ (2*s).choose s * F.card else 0) +
      (if i = j then deg F x * F.card ^ (2*s).choose s else 0) := by
  by_cases hj : j ∈ U
  · by_cases he : i = j
    · have hh := box_deg (cell F s {j}) (i,U) x
      have hh' : cell F s {j} (i,U) = F := by simp [cell,hu,hj,he]
      rw [hh'] at hh
      change deg (rows F s {j}) ((i,U),x) * F.card =
        deg F x * (rows F s {j}).card at hh
      rw [rows_single F s hr] at hh
      rw [hh]
      simp [he]
    · rw [unused F s j (i,U) x (by simp [cell,hu,hj,he]), zero_mul]
      exact Nat.zero_le _
  · have hh : deg (rows F s {j}) ((i,U),x) ≤ F.card ^ (2*s).choose s := by
      rw [← rows_single F s hr j]
      exact card_filter_le _ _
    rw [ite_eq_left (mem_compl.mpr hj)]
    exact le_trans (Nat.mul_le_mul_right _ hh) (Nat.le_add_right _ _)

/-- Each mask excludes s labels. At the other labels at most one
local family contributes a positive frequency, and it comes from F. -/
theorem rows_low (F : Family I) (hl : ∀ x, 2 * deg F x < F.card)
    (hm : 1 < F.card) (s : ℕ) (hr : Fintype.card J = 2*s+1)
    (p : (J × Finset J) × I) :
    2 * ∑ j : J, deg (rows F s {j}) p < Fintype.card J * F.card ^ (2*s).choose s := by
  rcases p with ⟨⟨i,U⟩,x⟩
  let m := F.card ^ (2*s).choose s
  have hm' : 0 < m := pow_pos (by omega : 0 < F.card) _
  by_cases hu : U.card = s+1
  · have hh := sum_le_sum (s := univ) (fun j _ => row_deg_le F s hr i j U hu x)
    rw [← sum_mul, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul,
      card_compl, hr, hu, show 2*s+1-(s+1) = s by omega, sum_ite_eq,
      ite_eq_left (mem_univ i)] at hh
    apply Nat.lt_of_mul_lt_mul_right (a := F.card)
    rw [mul_assoc, hr]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 hh) ?_
    change 2 * (s * (m * F.card) + deg F x * m) < (2*s+1) * m * F.card
    linarith only [Nat.mul_lt_mul_of_pos_right (hl x) hm']
  · have h₀ (j : J) : deg (rows F s {j}) ((i,U),x) = 0 :=
      unused F s j (i,U) x (by simp [cell,hu])
    simp only [h₀, sum_const_zero, mul_zero, hr]
    exact Nat.mul_pos (by omega) hm'

omit [Fintype I] in
theorem empty_right (F : Family I) (z : Finset I) :
    (((F ×ˢ ({∅} : Family I)).filter fun p => p.1 ∪ p.2 = z).card ≤ 1) := by
  apply card_le_one.mpr
  rintro ⟨a,b⟩ h ⟨c,d⟩ h'
  simp at h h'
  obtain ⟨⟨_,rfl⟩,h⟩ := h
  obtain ⟨⟨_,rfl⟩,h'⟩ := h'
  simpa using h.trans h'.symm

omit [Fintype I] in
theorem empty_left (F : Family I) (z : Finset I) :
    (((({∅} : Family I) ×ˢ F).filter fun p => p.1 ∪ p.2 = z).card ≤ 1) := by
  apply card_le_one.mpr
  rintro ⟨a,b⟩ h ⟨c,d⟩ h'
  simp at h h'
  obtain ⟨⟨_,rfl⟩,h⟩ := h
  obtain ⟨⟨_,rfl⟩,h'⟩ := h'
  simpa using h.trans h'.symm

/-- On a free block of the pair layer, exactly one of the two input
positions is free. The other is empty, so the union determines both. -/
theorem cell_fiber (F : Family I) (s : ℕ) (j k : J) (hne : j ≠ k)
    (p : J × Finset J) (z : Finset I) :
    (((cell F s {j} p ×ˢ cell F s {k} p).filter fun q => q.1 ∪ q.2 = z).card *
      (cell F s {j,k} p).card) ≤
      (cell F s {j} p).card * (cell F s {k} p).card := by
  rw [cell_card F s {j,k}]
  by_cases h : p ∈ free s {j,k}
  · rw [ite_eq_left h]
    rcases p with ⟨i,U⟩
    simp [free,insert_subset_iff] at h
    obtain ⟨hi,hu,hj,hk⟩ := h
    rcases hi with rfl | rfl
    · simp only [cell,hu,hj,hk,singleton_subset_iff,mem_singleton,hne,
        ite_true,ite_false,card_singleton,mul_one]
      simpa using Nat.mul_le_mul_right F.card (empty_right F z)
    · simp only [cell,hu,hj,hk,singleton_subset_iff,mem_singleton,hne.symm,
        ite_true,ite_false,card_singleton,one_mul]
      simpa using Nat.mul_le_mul_right F.card (empty_left F z)
  · rw [ite_eq_right h,mul_one,← card_product]
    exact card_filter_le _ _

theorem rows_preserve (F : Family I) (hm : 1 < F.card)
    (s : ℕ) (hs : 1 ≤ s) (hr : Fintype.card J = 2*s+1) :
    Preserves (J := J) (rows F s) (F.card ^ (2*s).choose s) := by
  intro j k hne z
  have h := prod_le_prod (s := univ)
    (fun p _ => cell_fiber F s j k hne p (part z p))
  rw [prod_mul_distrib,prod_mul_distrib,← box_card,← box_card,← box_card] at h
  have hp : (box (cell F s {j,k})).card = F.card ^ (2*s).choose s := by
    rw [← rows,rows_card,free_pair s hr hs j k hne]
  rw [hp, ← rows, ← rows, rows_single F s hr, rows_single F s hr] at h
  refine le_trans (box_fiber (cell F s {j}) (cell F s {k}) z) ?_
  exact Nat.le_of_mul_le_mul_right h (pow_pos (by omega : 0 < F.card) _)

end Payload

/-- An odd number of labels carries a copy of F with the same size
on every singleton and pair layer, and a uniform bound on union fibers. -/
theorem payload {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : Family I) (hc : Closed F) (hl : ∀ i, 2 * deg F i < F.card)
    (hm : 1 < F.card) (s : ℕ) (hs : 1 ≤ s) (hr : Fintype.card J = 2*s+1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (B : Finset J → Family W) (m : ℕ),
      1 < m ∧ System B m ∧ Preserves B m := by
  have hpos : 0 < (2*s).choose s := Nat.choose_pos (by omega)
  have hm' := Nat.one_lt_pow hpos.ne' hm
  refine ⟨(J × Finset J) × I, inferInstance, inferInstance, Payload.rows F s,
    F.card ^ (2*s).choose s, hm', ?_, Payload.rows_preserve F hm s hs hr⟩
  refine ⟨by omega, Payload.rows_single F s hr, Payload.rows_closed F hc s,
    Payload.rows_low F hl hm s hr, ?_⟩
  intro T ht
  rw [Payload.rows_card]
  exact Nat.pow_le_pow_right (by omega) (Payload.free_le s hr hs T ht)

end Capped
