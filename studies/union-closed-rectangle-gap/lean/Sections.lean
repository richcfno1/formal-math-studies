import TableDefs

/-! # The table obtained by removing a nonempty set of coordinates -/

namespace Rectangle
open Finset
variable {α : Type} [LinearOrder α]

/-- The labels attached to one outside row. -/
def sectionTags (G : Finset (Finset α)) (T x : Finset α) : Finset (Finset α) :=
  (G.filter fun g => g \ T = x).image fun g => g ∩ T

theorem section_tag_sub (G : Finset (Finset α)) (T x : Finset α) :
    sectionTags G T x ⊆ T.powerset := by
  intro z hz
  obtain ⟨_,_,rfl⟩ := mem_image.mp hz
  exact mem_powerset.mpr inter_subset_right

/-- The outside row and its label determine the original set. -/
theorem section_tag_card (G : Finset (Finset α)) (T x : Finset α) :
    (sectionTags G T x).card = Rectangle.count G T x := by
  apply card_image_of_injOn
  intro s hs t ht he
  change s ∩ T = t ∩ T at he
  calc
    s = s \ T ∪ s ∩ T := (sdiff_union_inter _ _).symm
    _ = t \ T ∪ t ∩ T := by rw [(mem_filter.mp hs).2,(mem_filter.mp ht).2,he]
    _ = t := sdiff_union_inter _ _

theorem section_empty_bound {G : Finset (Finset α)} (hg : ∅ ∉ G) (T : Finset α) :
    Rectangle.count G T ∅ < 2 ^ T.card := by
  rw [← section_tag_card,← card_powerset]
  refine card_lt_card ⟨section_tag_sub _ _ _,fun h => ?_⟩
  obtain ⟨s,hs,he⟩ := mem_image.mp (h (mem_powerset.mpr (empty_subset T)))
  have eq := sdiff_union_inter s T
  rw [(mem_filter.mp hs).2,he,union_empty] at eq
  exact hg (eq.symm ▸ (mem_filter.mp hs).1)

/-- A label shared by two rows is present on their union as well. -/
theorem section_tag_union {G : Finset (Finset α)} (hu : UC G) (T x y : Finset α) :
    sectionTags G T x ∩ sectionTags G T y ⊆ sectionTags G T (x ∪ y) := by
  intro z hz
  obtain ⟨hx,hy⟩ := mem_inter.mp hz
  obtain ⟨s,hs,hz₁⟩ := mem_image.mp hx
  obtain ⟨t,ht,hz₂⟩ := mem_image.mp hy
  obtain ⟨hsG,hsx⟩ := mem_filter.mp hs
  obtain ⟨htG,hty⟩ := mem_filter.mp ht
  refine mem_image.mpr ⟨s ∪ t,mem_filter.mpr ⟨hu _ hsG _ htG,?_⟩,?_⟩
  · rw [union_sdiff_distrib,hsx,hty]
  · rw [union_inter_distrib_right,hz₁,hz₂,union_self]

theorem section_merge {G : Finset (Finset α)} (hu : UC G) (T x y : Finset α) :
    Rectangle.count G T x + Rectangle.count G T y ≤
      Rectangle.count G T (x ∪ y) + 2 ^ T.card := by
  rw [← section_tag_card,← section_tag_card,← section_tag_card,
    ← card_union_add_card_inter,add_comm,← card_powerset]
  exact Nat.add_le_add (card_le_card (section_tag_union hu _ _ _))
    (card_le_card (union_subset (section_tag_sub _ _ _) (section_tag_sub _ _ _)))

theorem section_closed {G : Finset (Finset α)} (hu : UC G) (T : Finset α) :
    UC (Rectangle.support G T) := by
  intro x hx y hy
  obtain ⟨hne,hx'⟩ := mem_erase.mp hx
  have hn : (x ∪ y).Nonempty := union_nonempty.mpr (.inl (ne_empty_iff_nonempty.mp hne))
  refine mem_erase.mpr ⟨hn.ne_empty,?_⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx'
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_erase.mp hy).2
  exact mem_image.mpr ⟨s ∪ t,hu _ hs _ ht,union_sdiff_distrib _ _ _⟩

theorem section_count_sum (G : Finset (Finset α)) (T : Finset α) (Q : Finset (Finset α)) :
    (∑ x ∈ Q, Rectangle.count G T x) = (G.filter fun g => g \ T ∈ Q).card := by
  have hm : Set.MapsTo (fun g : Finset α => g \ T)
      ↑(G.filter fun g => g \ T ∈ Q) ↑Q := fun _ hg => (mem_filter.mp hg).2
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun x hx => congrArg card ?_
  ext g
  rw [mem_filter,mem_filter,mem_filter]
  exact ⟨fun e => ⟨⟨e.1,e.2 ▸ hx⟩,e.2⟩,fun e => ⟨e.1.1,e.2⟩⟩

theorem section_count_total (G : Finset (Finset α)) (T : Finset α) :
    (∑ x ∈ Rectangle.support G T, Rectangle.count G T x) + Rectangle.count G T ∅ =
      G.card := by
  have hn : ∅ ∉ Rectangle.support G T := notMem_erase _ _
  rw [add_comm,← sum_insert hn,section_count_sum]
  refine congrArg card (filter_eq_self.mpr ?_)
  intro g hg
  by_cases he : g \ T = ∅
  · exact mem_insert.mpr (.inl he)
  · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,mem_image_of_mem _ hg⟩))

theorem section_rare {G : Finset (Finset α)} (hg : Weak G) (T : Finset α) (i : α) :
    2 * (∑ x ∈ Rectangle.support G T with i ∈ x, Rectangle.count G T x) ≤ G.card := by
  rw [section_count_sum]
  refine (Nat.mul_le_mul_left 2 (card_le_card ?_)).trans (hg.2.2.2 i)
  intro g hg'
  obtain ⟨hm,hx⟩ := mem_filter.mp hg'
  exact mem_filter.mpr ⟨hm,(mem_sdiff.mp (mem_filter.mp hx).2).1⟩

/-- Deleting T from each row gives the outside support, with its section sizes
as weights. Minimality is only needed for the final condition on subfamilies. -/
theorem section_table {G : Finset (Finset α)} {T : Finset α} (hg : Least G)
    (hm : 4 ≤ G.card) (ht : T.Nonempty) (hp : 2 ≤ (Rectangle.support G T).card) :
    Table (Rectangle.support G T) (Rectangle.count G T) G.card (2^T.card) := by
  have hu := hg.1.2.2.1
  have he : ∅ ∉ Rectangle.support G T := notMem_erase _ _
  have ht' := section_count_total G T
  have hz := section_empty_bound hg.1.2.1 T
  refine ⟨Nat.le_self_pow (card_pos.mpr ht).ne' _,hm,hp,he,section_closed hu T,?_,
    fun x _ y _ => section_merge hu T x y,by omega,by omega,section_rare hg.1 T,?_⟩
  · intro x hx
    obtain ⟨s,hs,hx'⟩ := mem_image.mp (mem_erase.mp hx).2
    refine ⟨card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,hx'⟩⟩,?_⟩
    rw [← section_tag_card,← card_powerset]
    exact card_le_card (section_tag_sub _ _ _)
  · intro Q hq hn hl hc
    by_contra! hh
    exact hl.not_ge (hg.2 Q ⟨hn,notMem_mono hq he,hc,hh⟩)

end Rectangle
