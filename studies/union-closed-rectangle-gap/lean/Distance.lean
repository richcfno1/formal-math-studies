import Sections

/-! # Symmetric difference from a full rectangle of labelled rows -/

namespace Rectangle
open Finset
open scoped symmDiff
variable {α : Type} [LinearOrder α]

def rectangle (Q : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  (Q ×ˢ T.powerset).image fun p => p.1 ∪ p.2

theorem support_disjoint {G : Finset (Finset α)} {T x : Finset α}
    (hx : x ∈ Rectangle.support G T) : Disjoint x T := by
  obtain ⟨g,_,rfl⟩ := mem_image.mp (mem_erase.mp hx).2
  exact sdiff_disjoint

/-- Removing T recovers the outside row, and intersecting with T
recovers the label. -/
theorem rectangle_inverse {Q : Finset (Finset α)} {T : Finset α}
    (hq : ∀ x ∈ Q, Disjoint x T) {p : Finset α × Finset α}
    (hp : p ∈ Q ×ˢ T.powerset) :
    ((p.1 ∪ p.2) \ T, (p.1 ∪ p.2) ∩ T) = p := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hd := hq p.1 hx
  have hs := mem_powerset.mp hy
  rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint hd,sdiff_eq_empty_iff_subset.mpr hs,
    union_empty,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,
    inter_eq_left.mpr hs,empty_union]

theorem rectangle_card {Q : Finset (Finset α)} {T : Finset α}
    (hq : ∀ x ∈ Q, Disjoint x T) : (rectangle Q T).card = 2^T.card * Q.card := by
  have hi : Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ p.2) ↑(Q ×ˢ T.powerset) := by
    intro p hp q hq' he
    change p.1 ∪ p.2 = q.1 ∪ q.2 at he
    have eq := congrArg (fun g => (g \ T,g ∩ T)) he
    simpa only [rectangle_inverse hq hp,rectangle_inverse hq hq'] using eq
  rw [rectangle,card_image_of_injOn hi,card_product,card_powerset,Nat.mul_comm]

theorem rectangle_mem {Q : Finset (Finset α)} {T g : Finset α}
    (hq : ∀ x ∈ Q, Disjoint x T) : g ∈ rectangle Q T ↔ g \ T ∈ Q := by
  constructor
  · intro hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    have he := congrArg Prod.fst (rectangle_inverse hq hp)
    change (p.1 ∪ p.2) \ T = p.1 at he
    rw [he]
    exact (mem_product.mp hp).1
  · intro hg
    exact mem_image.mpr ⟨(g \ T,g ∩ T),mem_product.mpr
      ⟨hg,mem_powerset.mpr inter_subset_right⟩,sdiff_union_inter _ _⟩

theorem symmetric_card (G H : Finset (Finset α)) :
    ((G ∆ H).card : ℤ) = (G.card:ℤ) + H.card - 2 * (G ∩ H).card := by
  have hd : Disjoint (G \ H) (H \ G) :=
    disjoint_left.mpr fun _ hg hh => (mem_sdiff.mp hg).2 (mem_sdiff.mp hh).1
  have h₁ := card_sdiff_add_card_inter G H
  have h₂ := card_sdiff_add_card_inter H G
  rw [inter_comm H G] at h₂
  rw [Finset.symmDiff_def,card_union_of_disjoint hd]
  omega

/-- The section counts determine the intersection, so their integer loss
is exactly the number of rows in the symmetric difference. -/
theorem distance_eq {G Q : Finset (Finset α)} {T : Finset α}
    (hq : ∀ x ∈ Q, Disjoint x T) :
    ((G ∆ rectangle Q T).card : ℤ) =
      loss (Rectangle.count G T) G.card (2^T.card) Q := by
  have eq : G ∩ rectangle Q T = G.filter (fun g => g \ T ∈ Q) := by
    ext g
    rw [mem_inter,mem_filter,rectangle_mem hq]
  rw [symmetric_card,rectangle_card hq,eq,loss,section_count_sum,Nat.cast_mul]

end Rectangle
