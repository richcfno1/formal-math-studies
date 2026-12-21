import Blocks

/-! # Arbitrary bases when the empty outside trace is light -/

namespace Rectangle
open Finset
open scoped symmDiff
variable {α : Type} [LinearOrder α] {G Q : Finset (Finset α)} {T : Finset α}

theorem support_many (hg : Weak G) (hl : 2 * Rectangle.count G T ∅ < G.card) :
    2 ≤ (Rectangle.support G T).card := by
  by_contra! hs
  have hb := thin_overlap hg (T := T) (Subset.refl _) (by omega)
  have hc := section_count_total G T
  omega

theorem observed_gap (hg : Least G) (ht : T.Nonempty) (hm : 2 ^ T.card < G.card)
    (hl : 2 * Rectangle.count G T ∅ < G.card) (he : ∅ ∉ Q) :
    ((2 ^ T.card : ℕ) : ℤ) < loss (Rectangle.count G T) G.card (2^T.card) Q := by
  have hp := support_many hg.1 hl
  have hs := table_strict (section_table hg (least_big hg) ht hp) hm
    (show Q ∩ Rectangle.support G T ⊆ Rectangle.support G T from inter_subset_right)
  have hc := Nat.mul_le_mul_left (2 ^ T.card)
    (card_le_card (show Q ∩ Rectangle.support G T ⊆ Q from inter_subset_left))
  unfold loss at hs ⊢
  rw [restrict_count G T he, ← Nat.cast_mul] at hs
  rw [← Nat.cast_mul]
  omega

/-- When the whole family fits in one section, every nonempty trace
has multiplicity at most half a section by the column condition. -/
theorem light_traces (hg : Weak G) (hm : G.card ≤ 2 ^ T.card)
    (he : ∅ ∉ Q) :
    (G.card : ℤ) ≤ loss (Rectangle.count G T) G.card (2^T.card) Q := by
  have hw : 2 * (∑ x ∈ Q, Rectangle.count G T x) ≤ 2 ^ T.card * Q.card := by
    rw [two_mul, ← sum_add_distrib, Nat.mul_comm]
    apply le_trans _ (sum_const_nat (s := Q) (f := fun _ => 2 ^ T.card)
      (fun _ _ => rfl)).le
    apply sum_le_sum
    intro x hx
    have hne : x ≠ ∅ := fun e => he (e ▸ hx)
    obtain ⟨i,hi⟩ := nonempty_of_ne_empty hne
    have hb : Rectangle.count G T x ≤ (G.filter fun g => i ∈ g).card := by
      apply card_le_card
      intro g h
      obtain ⟨ha,hg'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨ha,(mem_sdiff.mp (hg' ▸ hi : i ∈ g \ T)).1⟩
    have := hg.2.2.2 i
    omega
  unfold loss
  rw [← Nat.cast_mul]
  omega

/-- A condition under which the base may include the empty trace.
For M at most one capacity the empty rectangle is optimal. -/
theorem all_bases (hg : Least G) (ht : T.Nonempty)
    (hl : 2 * Rectangle.count G T ∅ ≤ 2 ^ T.card) (hd : ∀ x ∈ Q, Disjoint x T) :
    min G.card (2 ^ T.card + 2) ≤ (G ∆ rectangle Q T).card := by
  have he := notMem_erase (∅ : Finset α) Q
  have hw : loss (Rectangle.count G T) G.card (2^T.card) (Q.erase ∅) ≤
      loss (Rectangle.count G T) G.card (2^T.card) Q := by
    by_cases h : ∅ ∈ Q
    · rw [loss_erase h]
      omega
    · rw [erase_eq_of_notMem h]
  rw [← distance_eq hd] at hw
  rcases le_or_gt G.card (2 ^ T.card) with hm | hm
  · have := light_traces hg.1 hm he
    omega
  have hb := observed_gap hg ht hm (by omega) he
  have hn : Even ((2:ℕ) ^ T.card) := Nat.even_pow.mpr ⟨by decide, (card_pos.mpr ht).ne'⟩
  have := even_gap (least_even hg) hn hb
  omega

end Rectangle
