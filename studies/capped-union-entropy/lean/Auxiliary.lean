import Systems
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Capped
open Finset

variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem distinguish (S : Finset J) (a b : J) (ha : a ∈ S) (hb : b ∉ S)
    (j k : J) (hne : j ≠ k) : ∃ e : Equiv.Perm J, e j ∈ S ∧ e k ∉ S := by
  let g := Equiv.swap j a
  have hg : g j = a := Equiv.swap_apply_left _ _
  have hk : a ≠ g k := by
    rw [← hg]
    exact g.injective.ne hne
  have hab : a ≠ b := by rintro rfl; exact hb ha
  refine ⟨g.trans (Equiv.swap (g k) b), ?_, ?_⟩
  · simpa only [Equiv.trans_apply, hg, Equiv.swap_apply_of_ne_of_ne hk hab] using ha
  · simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using hb

/-- The pivot chooses one of the two sections in this block. -/
def block (F : Family I) (i : I) (S T : Finset J) (e : Equiv.Perm J) : Family I :=
  F.filter fun x => i ∈ x ↔ ∃ j ∈ T, e j ∈ S

omit [Fintype J] in
theorem block_single (F : Family I) (i : I) (S : Finset J) (j : J)
    (e : Equiv.Perm J) :
    block F i S {j} e =
      if e j ∈ S then F.filter (fun x => i ∈ x) else F.filter (fun x => i ∉ x) := by
  by_cases h : e j ∈ S <;> simp [block, h]

omit [Fintype J] [DecidableEq J] in
theorem weighted_sum (f : J → ℕ) (S : Finset J) (w m d n : ℕ)
    (hn : 0 < n) (hc : S.card = w * n) (hf : ∀ j ∈ S, f j * n = d * m) :
    ∑ j ∈ S, f j = w * d * m := by
  apply Nat.eq_of_mul_eq_mul_right hn
  rw [sum_mul, sum_congr rfl hf, sum_const, hc, smul_eq_mul]
  ring

theorem deg_split (F : Family I) (i t : I) :
    deg (F.filter fun x => i ∈ x) t + deg (F.filter fun x => i ∉ x) t = deg F t := by
  unfold deg
  rw [filter_comm (fun x => i ∈ x), filter_comm (fun x => i ∉ x)]
  exact card_filter_add_card_filter_not _

omit [Fintype J] in
theorem block_pos (F : Family I) (i : I) (hi : 0 < deg F i) (hl : 2 * deg F i < F.card)
    (S T : Finset J) (e : Equiv.Perm J) :
    0 < (block F i S T e).card := by
  unfold deg at hi hl
  have hv := card_filter_add_card_filter_not (s := F) (fun x => i ∈ x)
  by_cases h : ∃ j ∈ T, e j ∈ S
  · simpa [block, h] using hi
  · simpa [block, h] using (show 0 < (F.filter fun x => i ∉ x).card by omega)

variable [Fintype I]

/-- In each permuted block, all but one of the singleton labels account
for exactly w full copies of the old frequencies. -/
theorem aux_low (F : Family I) (hl : ∀ i, 2 * deg F i < F.card)
    (i : I) (hi : 0 < deg F i) (w : ℕ) (hw : 2 ≤ w) (hr : Fintype.card J = w * F.card + 1)
    (S : Finset J) (hc : S.card = w * deg F i) (b : J) (hb : b ∈ Sᶜ)
    (m : ℕ) (hm : 0 < m) (hs : ∀ j : J, (box (block F i S {j})).card = m)
    (e : Equiv.Perm J) (t : I) :
    2 * ∑ j : J, deg (box (block F i S {j})) (e,t) < Fintype.card J * m := by
  let X := F.filter fun x => i ∈ x
  let Y := F.filter fun x => i ∉ x
  have hc' : X.card + Y.card = F.card := card_filter_add_card_filter_not _
  have hx : 0 < X.card := hi
  have hy : 0 < Y.card := by
    have hi' : 2 * X.card < F.card := hl i
    omega
  let f := fun j => deg (box (block F i S {e.symm j})) (e,t)
  have hf (j : J) :
      f j * (if j ∈ S then X else Y).card = deg (if j ∈ S then X else Y) t * m := by
    have h := box_deg (block F i S {e.symm j}) e t
    rw [hs, block_single, Equiv.apply_symm_apply] at h
    exact h
  have h₁ : ∑ j ∈ S, f j = w * deg X t * m := by
    apply weighted_sum _ _ _ _ _ _ hx hc
    intro j hj
    simpa only [ite_eq_left hj] using hf j
  have h₀ : ∑ j ∈ Sᶜ.erase b, f j = w * deg Y t * m := by
    apply weighted_sum _ _ _ _ _ _ hy
    · change S.card = w * X.card at hc
      rw [card_erase_of_mem hb, card_compl, hr, ← hc', mul_add, hc]
      omega
    · intro j hj
      simpa only [ite_eq_right (mem_compl.mp (mem_erase.mp hj).2)] using hf j
  have hb' : f b ≤ m := by
    exact (card_le_card (filter_subset _ (box (block F i S {e.symm b})))).trans (hs _).le
  have hsum : ∑ j : J, f j ≤ (w * deg F t + 1) * m := by
    rw [← sum_add_sum_compl S f, ← sum_erase_add _ f hb, h₁, h₀]
    have ht : deg X t + deg Y t = deg F t := deg_split F i t
    rw [← ht, mul_add, add_mul, add_mul, one_mul, ← add_assoc]
    exact Nat.add_le_add_left hb' _
  have hstrict : 2 * (w * deg F t + 1) < Fintype.card J := by
    rw [hr]
    have h := Nat.mul_le_mul_left w (show 2 * deg F t + 1 ≤ F.card from hl t)
    rw [mul_add, mul_one, mul_left_comm] at h
    omega
  have heq : ∑ j : J, deg (box (block F i S {j})) (e,t) = ∑ j : J, f j :=
    (e.symm.sum_comp (fun j => deg (box (block F i S {j})) (e,t))).symm
  rw [heq]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 hsum)
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hstrict hm

/-- A pivot with strictly fewer ones than zeros yields disjoint singleton
boxes and a strict size gap for all larger label sets. -/
theorem auxiliary {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : Family I) (hc : Closed F) (hl : ∀ i, 2 * deg F i < F.card)
    (i : I) (hi : 0 < deg F i) (w : ℕ) (hw : 2 ≤ w)
    (hr : Fintype.card J = w * F.card + 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (B : Finset J → Family W) (m : ℕ),
      System B m ∧ Suppresses B m := by
  have hlt := hl i
  have hws : w * deg F i < Fintype.card J := by
    rw [hr]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left w (by omega))
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset J))
    (n := w * deg F i) (by rw [card_univ]; exact hws.le)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by
    rw [hs]; exact Nat.mul_pos (by omega) hi)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Sᶜ.card by rw [card_compl, hs]; omega)
  have hsep := distinguish S a b ha (mem_compl.mp hb)
  let B (T : Finset J) := box (block F i S T)
  let m := (B {a}).card
  have hm : 0 < m := by
    unfold m B
    rw [box_card]
    exact prod_pos fun _ _ => block_pos F i hi hlt _ _ _
  have hsingle (j : J) : (B {j}).card = m := by
    unfold m B
    rw [box_card, box_card]
    apply Fintype.prod_equiv (Equiv.mulRight (Equiv.swap a j))
    intro e
    change (block F i S {j} e).card = (block F i S {a} (e * Equiv.swap a j)).card
    rw [block_single, block_single, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hgap (T : Finset J) (ht : 2 ≤ T.card) : (B T).card < m := by
    obtain ⟨j,hj,k,hk,hne⟩ := one_lt_card.mp ht
    rw [← hsingle j]
    unfold B
    rw [box_card, box_card]
    have hparts : deg F i < (F.filter fun x => i ∉ x).card := by
      have hh := card_filter_add_card_filter_not (s := F) (fun x => i ∈ x)
      unfold deg at hlt ⊢
      omega
    apply prod_lt_prod₀ (fun _ _ => block_pos F i hi hlt _ _ _)
    · intro e _
      by_cases h : e j ∈ S
      · have hT : ∃ l ∈ T, e l ∈ S := ⟨j,hj,h⟩
        simp [block, hT, h]
      · by_cases hT : ∃ l ∈ T, e l ∈ S
        · simpa [block,hT,h,deg] using hparts.le
        · simp [block,hT,h]
    · obtain ⟨e,he,he'⟩ := hsep k j hne.symm
      have hT : ∃ l ∈ T, e l ∈ S := ⟨k,hk,he⟩
      refine ⟨e, mem_univ e, ?_⟩
      simpa [block,hT,he',deg] using hparts
  refine ⟨Equiv.Perm J × I, inferInstance, inferInstance, B, m,
    ⟨hm, hsingle, ?_, ?_, fun T ht => (hgap T ht).le⟩, ⟨hgap, ?_⟩⟩
  · intro T V x hx y hy
    apply (mem_box _ _).mpr
    intro e
    obtain ⟨hxf,hxi⟩ := mem_filter.mp ((mem_box _ _).mp hx e)
    obtain ⟨hyf,hyi⟩ := mem_filter.mp ((mem_box _ _).mp hy e)
    rw [part_union]
    refine mem_filter.mpr ⟨hc _ hxf _ hyf, ?_⟩
    rw [mem_union,hxi,hyi]
    constructor
    · rintro (⟨j,hj,he⟩|⟨j,hj,he⟩)
      · exact ⟨j,mem_union_left _ hj,he⟩
      · exact ⟨j,mem_union_right _ hj,he⟩
    · rintro ⟨j,hj,he⟩
      rcases mem_union.mp hj with h | h
      · exact Or.inl ⟨j,h,he⟩
      · exact Or.inr ⟨j,h,he⟩
  · rintro ⟨e,t⟩
    exact aux_low F hl i hi w hw hr S hs b hb m hm hsingle e t
  · intro j k hne
    obtain ⟨e,hej,hek⟩ := hsep j k hne
    apply disjoint_left.mpr
    intro x hx hy
    have h₁ := (mem_box _ _).mp hx e
    have h₀ := (mem_box _ _).mp hy e
    rw [block_single, ite_eq_left hej] at h₁
    rw [block_single, ite_eq_right hek] at h₀
    exact (mem_filter.mp h₀).2 (mem_filter.mp h₁).2

end Capped
