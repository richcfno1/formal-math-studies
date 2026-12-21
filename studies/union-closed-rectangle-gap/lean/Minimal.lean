import TableDefs

/-! # Reduction to a smallest family of nonempty rows -/

namespace Rectangle
open Finset
variable {α : Type} [LinearOrder α]

def Bad (G : Finset (Finset α)) : Prop :=
  UC G ∧ (∃ x ∈ G, x.Nonempty) ∧
    ∀ i : α, 2 * (G.filter fun x => i ∈ x).card < G.card

theorem erase_empty_weak {F : Finset (Finset α)} (h : Bad F) : Weak (F.erase ∅) := by
  obtain ⟨hu, ⟨x, hx, hx'⟩, hf⟩ := h
  refine ⟨⟨x, mem_erase.mpr ⟨hx'.ne_empty, hx⟩⟩, notMem_erase _ _, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨hne, ha⟩ := mem_erase.mp ha
    exact mem_erase.mpr
      ⟨((nonempty_of_ne_empty hne).mono subset_union_left).ne_empty,
       hu a ha b (mem_erase.mp hb).2⟩
  · intro i
    have hlt := hf i
    rw [filter_erase]
    have hle : ((F.filter fun a => i ∈ a).erase ∅).card ≤
        (F.filter fun a => i ∈ a).card := card_erase_le
    by_cases he : ∅ ∈ F
    · rw [card_erase_of_mem he]
      omega
    · rw [erase_eq_of_notMem he]
      omega

theorem insert_empty_bad {G : Finset (Finset α)} (h : Weak G) : Bad (insert ∅ G) := by
  obtain ⟨⟨x, hx⟩, he, hu, hf⟩ := h
  refine ⟨?_, ⟨x, mem_insert_of_mem hx, nonempty_of_ne_empty (by
    rintro rfl
    exact he hx)⟩, ?_⟩
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha'
    · simpa only [empty_union] using hb
    rcases mem_insert.mp hb with rfl | hb'
    · simpa only [union_empty] using ha
    exact mem_insert_of_mem (hu a ha' b hb')
  · intro i
    rw [filter_insert, ite_eq_right (notMem_empty i), card_insert_of_notMem he]
    exact Nat.lt_succ_of_le (hf i)

theorem subproblem_iff :
    (∃ F : Finset (Finset α), Bad F) ↔ (∃ G : Finset (Finset α), Least G) := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    have hex : ∃ n : ℕ, ∃ G : Finset (Finset α), Weak G ∧ G.card = n :=
      ⟨_, _, erase_empty_weak hF, rfl⟩
    obtain ⟨G, hG, hcard⟩ := Nat.find_spec hex
    refine ⟨G, hG, ?_⟩
    intro H hH
    rw [hcard]
    exact Nat.find_min' hex ⟨H, hH, rfl⟩
  · rintro ⟨G, hG⟩
    exact ⟨_, insert_empty_bad hG.1⟩

theorem weak_misses {G : Finset (Finset α)} (h : Weak G) (i : α) :
    ∃ x ∈ G, i ∉ x := by
  have hsum := card_filter_add_card_filter_not (s := G) (fun x => i ∈ x)
  have hfreq := h.2.2.2 i
  have hpos := h.1.card_pos
  have hmiss : 0 < (G.filter fun x => i ∉ x).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp hmiss
  exact ⟨x, mem_filter.mp hx⟩

theorem least_big {G : Finset (Finset α)} (h : Least G) : 4 ≤ G.card := by
  obtain ⟨x, hx⟩ := h.1.1
  obtain ⟨i, hi⟩ := nonempty_of_ne_empty (show x ≠ ∅ from by
    rintro rfl
    exact h.1.2.1 hx)
  obtain ⟨y, hy, hiy⟩ := weak_misses h.1 i
  obtain ⟨j, hj⟩ := nonempty_of_ne_empty (show y ≠ ∅ from by
    rintro rfl
    exact h.1.2.1 hy)
  have htwo : 1 < (G.filter fun z => j ∈ z).card := by
    refine one_lt_card.mpr ⟨y, mem_filter.mpr ⟨hy, hj⟩, x ∪ y,
      mem_filter.mpr ⟨h.1.2.2.1 x hx y hy, mem_union_right x hj⟩, ?_⟩
    intro heq
    exact hiy (heq.symm ▸ mem_union_left y hi)
  have hfreq := h.1.2.2.2 j
  omega

-- A row of minimum size cannot be the union of two surviving rows.
theorem least_even {G : Finset (Finset α)} (h : Least G) : Even G.card := by
  classical
  rw [Nat.even_iff]
  by_contra hodd
  obtain ⟨y, hy⟩ := h.1.1
  have hex : ∃ n : ℕ, ∃ x ∈ G, x.card = n := ⟨_, y, hy, rfl⟩
  obtain ⟨x, hx, hsize⟩ := Nat.find_spec hex
  have hbig := least_big h
  have herase := card_erase_of_mem hx
  have hw : Weak (G.erase x) := by
    refine ⟨card_pos.mp (by omega), fun he => h.1.2.1 (mem_erase.mp he).2, ?_, ?_⟩
    · intro a ha b hb
      obtain ⟨hne, ha⟩ := mem_erase.mp ha
      refine mem_erase.mpr ⟨?_, h.1.2.2.1 a ha b (mem_erase.mp hb).2⟩
      intro heq
      have hle : x.card ≤ a.card := hsize ▸ Nat.find_min' hex ⟨a, ha, rfl⟩
      exact hne (eq_of_subset_of_card_le (heq ▸ subset_union_left) hle)
    · intro i
      have hfreq := h.1.2.2.2 i
      have hle := card_le_card (filter_subset_filter (fun z => i ∈ z) (erase_subset x G))
      omega
  have hmin := h.2 _ hw
  omega

-- With a singleton row, adjoining its point injects all missing rows
-- into the containing rows other than the singleton itself.
theorem weak_no_singleton {G : Finset (Finset α)} (h : Weak G) (i : α) :
    {i} ∉ G := by
  intro hi
  have hle : (G.filter fun x => i ∉ x).card ≤
      ((G.filter fun x => i ∈ x).erase {i}).card := by
    apply card_le_card_of_injOn (fun x => insert i x)
    · intro x hx
      obtain ⟨hx, hix⟩ := mem_filter.mp hx
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨?_, mem_insert_self i x⟩⟩
      · intro heq
        have hx0 := congrArg (fun z : Finset α => z.erase i) heq
        simp only [erase_insert hix, erase_singleton] at hx0
        exact h.2.1 (hx0 ▸ hx)
      · simpa only [singleton_union] using h.2.2.1 {i} hi x hx
    · intro x hx y hy heq
      have hix := (mem_filter.mp hx).2
      have hiy := (mem_filter.mp hy).2
      simpa only [erase_insert hix, erase_insert hiy] using
        congrArg (fun z : Finset α => z.erase i) heq
  have hmem : {i} ∈ G.filter fun x => i ∈ x :=
    mem_filter.mpr ⟨hi, mem_singleton_self i⟩
  rw [card_erase_of_mem hmem] at hle
  have hpos := card_pos.mpr (show (G.filter fun x => i ∈ x).Nonempty from ⟨_, hmem⟩)
  have hsum := card_filter_add_card_filter_not (s := G) (fun x => i ∈ x)
  have hfreq := h.2.2.2 i
  omega

theorem weak_sdiff_mem {G : Finset (Finset α)} (h : Weak G) (i : α)
    {x : Finset α} (hx : x ∈ G) : x \ {i} ∈ support G {i} := by
  refine mem_erase.mpr ⟨?_, mem_image.mpr ⟨x, hx, rfl⟩⟩
  intro heq
  rcases subset_singleton_iff.mp (sdiff_eq_empty_iff_subset.mp heq) with rfl | rfl
  · exact h.2.1 hx
  · exact weak_no_singleton h i hx

theorem singleton_support {G : Finset (Finset α)} (h : Least G) (i : α) :
    2 ≤ (Rectangle.support G {i}).card := by
  obtain ⟨x, hx, hix⟩ := weak_misses h.1 i
  obtain ⟨j, hj⟩ := nonempty_of_ne_empty (show x ≠ ∅ from by
    rintro rfl
    exact h.1.2.1 hx)
  obtain ⟨y, hy, hjy⟩ := weak_misses h.1 j
  refine one_lt_card.mpr ⟨_, weak_sdiff_mem h.1 i hx, _, weak_sdiff_mem h.1 i hy, ?_⟩
  intro heq
  rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hix] at heq
  exact hjy (mem_sdiff.mp (heq ▸ hj : j ∈ y \ {i})).1

end Rectangle
