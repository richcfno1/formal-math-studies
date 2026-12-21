import Blocks

/-! # Equality for even union-closed bases -/

namespace Rectangle
open Finset
open scoped symmDiff

variable {α : Type} [LinearOrder α] {G B Q : Finset (Finset α)} {T : Finset α}

/-- Every bit of a column imbalance must be paid for by a row change.
At equality all changes point in the same direction. -/
theorem tight_column (i : α) {k : ℕ}
    (hg : 2 * (G.filter fun x => i ∈ x).card ≤ G.card)
    (hb : B.card + k ≤ 2 * (B.filter fun x => i ∈ x).card)
    (hl : (G ∆ B).card ≤ k) :
    (G ∆ B).card = k ∧ 2 * (G.filter fun x => i ∈ x).card = G.card ∧
    (∀ x ∈ B \ G, i ∈ x) ∧ (∀ x ∈ G \ B, i ∉ x) := by
  let A := G.filter fun x => i ∈ x
  let D := B.filter fun x => i ∈ x
  have hi : D \ A ⊆ B \ G := by
    intro x hx
    obtain ⟨hd,ha⟩ := mem_sdiff.mp hx
    obtain ⟨hbx,hi⟩ := mem_filter.mp hd
    exact mem_sdiff.mpr ⟨hbx, fun h => ha (mem_filter.mpr ⟨h,hi⟩)⟩
  have hh := card_le_card hi
  have hd := card_sdiff_add_card_inter D A
  have ha := card_sdiff_add_card_inter A D
  have hc := card_sdiff_add_card_inter B G
  have hs := symmetric_card G B
  rw [inter_comm B G] at hc
  rw [inter_comm D A] at hd
  change 2 * A.card ≤ G.card at hg
  change B.card + k ≤ 2 * D.card at hb
  have he : D \ A = B \ G := eq_of_subset_of_card_le hi (by omega)
  have hz : A \ D = ∅ := card_eq_zero.mp (by omega)
  refine ⟨by omega, by change 2 * A.card = _; omega, ?_, ?_⟩
  · intro x hx
    rw [← he] at hx
    exact (mem_filter.mp (mem_sdiff.mp hx).1).2
  · intro x hx hi'
    obtain ⟨hxg,hxb⟩ := mem_sdiff.mp hx
    have hm : x ∈ A \ D :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxg,hi'⟩, fun h => hxb (mem_filter.mp h).1⟩
    rw [hz] at hm
    exact notMem_empty x hm

theorem rectangle_column (hd : ∀ x ∈ Q, Disjoint x T) {i : α} (hi : i ∉ T) :
    ((rectangle Q T).filter fun x => i ∈ x).card =
      2 ^ T.card * (Q.filter fun x => i ∈ x).card := by
  have hd' : ∀ x ∈ Q.filter (fun x => i ∈ x), Disjoint x T :=
    fun _ hx => hd _ (mem_filter.mp hx).1
  rw [← rectangle_card hd']
  refine congrArg card ?_
  ext x
  rw [mem_filter, rectangle_mem hd, rectangle_mem hd', mem_filter, mem_sdiff]
  simp only [hi, not_false_eq_true, and_true]

/-- The witness is a balanced column separating every added row
from every deleted row. -/
theorem even_base_rigidity (hg : Least G) (hd : ∀ x ∈ Q, Disjoint x T)
    (hn : Q.Nonempty) (he : ∅ ∉ Q) (hc : UC Q) (hk : Q.card < G.card)
    (hp : Even Q.card) (hl : (G ∆ rectangle Q T).card ≤ 2 * 2 ^ T.card) :
    ∃ i : α, i ∉ T ∧ (G ∆ rectangle Q T).card = 2 * 2 ^ T.card ∧
      2 * (G.filter fun x => i ∈ x).card = G.card ∧
      (∀ x ∈ rectangle Q T \ G, i ∈ x) ∧ (∀ x ∈ G \ rectangle Q T, i ∉ x) := by
  have hw : ∃ i : α, Q.card < 2 * (Q.filter fun x => i ∈ x).card := by
    by_contra! h
    exact hk.not_ge (hg.2 Q ⟨hn,he,hc,h⟩)
  obtain ⟨i,hi⟩ := hw
  have ht : i ∉ T := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q.filter fun x => i ∈ x).card by omega)
    exact disjoint_left.mp (hd x (mem_filter.mp hx).1) (mem_filter.mp hx).2
  refine ⟨i,ht,tight_column i (hg.1.2.2.2 i) ?_ hl⟩
  rw [rectangle_card hd, rectangle_column hd ht]
  rw [Nat.even_iff] at hp
  have h₂ : Q.card + 2 ≤ 2 * (Q.filter fun x => i ∈ x).card := by omega
  have h₃ := Nat.mul_le_mul_left (2 ^ T.card) h₂
  rw [Nat.mul_add, Nat.mul_comm _ 2, Nat.mul_left_comm _ 2] at h₃
  exact h₃

end Rectangle
