import Strict
import Distance
import Minimal

/-! # Bounds for arbitrary rectangles, including unobserved outside rows -/

namespace Rectangle
open Finset

variable {α : Type} [LinearOrder α]
variable {P Q : Finset (Finset α)} {w : Finset α → ℕ} {M N : ℕ}

open scoped symmDiff
variable {G : Finset (Finset α)} {T : Finset α}

omit [LinearOrder α] in
theorem even_gap (hm : Even M) (hn : Even N) (hl : (N : ℤ) < loss w M N Q) :
    (N : ℤ) + 2 ≤ loss w M N Q := by
  have he := hn.mul_right Q.card
  rw [Nat.even_iff] at he hm hn
  unfold loss at hl ⊢
  rw [← Nat.cast_mul] at hl ⊢
  omega

/-- Discarding unobserved outside rows preserves the total overlap. -/
theorem restrict_count (G : Finset (Finset α)) (T : Finset α) (he : ∅ ∉ Q) :
    (∑ x ∈ Q ∩ Rectangle.support G T, Rectangle.count G T x) =
    ∑ x ∈ Q, Rectangle.count G T x := by
  rw [section_count_sum, section_count_sum]
  refine congrArg card (filter_congr ?_)
  intro g hg
  rw [mem_inter]
  exact and_iff_left_of_imp fun hx =>
    mem_erase.mpr ⟨fun h => he (h ▸ hx), mem_image_of_mem _ hg⟩

theorem thin_overlap (hg : Weak G) (hq : Q ⊆ Rectangle.support G T) (hs : Q.card ≤ 1) :
    2 * (∑ x ∈ Q, Rectangle.count G T x) ≤ G.card := by
  by_cases hn : Q.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi⟩ := nonempty_of_ne_empty (mem_erase.mp (hq hx)).1
    apply le_trans _ (section_rare hg T i)
    apply Nat.mul_le_mul_left
    apply sum_le_sum_of_subset
    intro y hy
    exact mem_filter.mpr ⟨hq hy, (card_le_one.mp hs x hx y hy) ▸ hi⟩
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp

/-- At least two nonempty outside patterns suffice. They need not occur
in the original family. -/
theorem large_base (hg : Least G) (ht : T.Nonempty) (he : ∅ ∉ Q) (hk : 2 ≤ Q.card) :
    ((2 ^ T.card : ℕ) : ℤ) < loss (Rectangle.count G T) G.card (2^T.card) Q := by
  let P := Rectangle.support G T
  have hw := restrict_count G T he
  by_cases hs : (Q ∩ P).card ≤ 1
  · have hc := thin_overlap hg.1 inter_subset_right hs
    rw [hw] at hc
    have h₂ := Nat.mul_le_mul_left (2 ^ T.card) hk
    have h₀ : 0 < (2:ℕ) ^ T.card := Nat.pow_pos (by decide)
    rw [Nat.mul_two] at h₂
    unfold loss
    rw [← Nat.cast_mul]
    omega
  have hp := card_le_card (show Q ∩ P ⊆ P from inter_subset_right)
  have htab := section_table hg (least_big hg) ht (show 2 ≤ P.card by omega)
  have hn : (Q ∩ P).Nonempty := card_pos.mp (by omega)
  have hb := nonempty_strict htab inter_subset_right hn
  have hc := Nat.mul_le_mul_left (2 ^ T.card) (card_le_card (show Q ∩ P ⊆ Q from inter_subset_left))
  dsimp only [P] at hc
  unfold loss at hb ⊢
  rw [hw, ← Nat.cast_mul] at hb
  rw [← Nat.cast_mul]
  omega

theorem rectangle_gap (hg : Least G) (ht : T.Nonempty) (he : ∅ ∉ Q)
    (hd : ∀ x ∈ Q, Disjoint x T) (hk : 2 ≤ Q.card) :
    2 ^ T.card + 2 ≤ (G ∆ rectangle Q T).card := by
  have hn : Even ((2:ℕ) ^ T.card) := Nat.even_pow.mpr ⟨by decide, (card_pos.mpr ht).ne'⟩
  have hb := even_gap (least_even hg) hn (large_base hg ht he hk)
  rw [← distance_eq hd] at hb
  omega

end Rectangle
