import SlopeDefs

namespace Slope

open Finset

variable {α : Type} [DecidableEq α] {B : Fam α} {h : ℕ}

/-- Trim by deleting maximal rows, preserving closure under intersections. -/
theorem trim_slice (ic : IC B) (hb : h ≤ B.card) :
    ∃ C ⊆ B, IC C ∧ C.card = h := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : B.card = h
    · exact ⟨B, Subset.rfl, ic, he⟩
    have hn : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨b, hmem, hmax⟩ := exists_max_image B Finset.card hn
    have hi : IC (B.erase b) := by
      intro u hu v hv
      obtain ⟨hne, hu'⟩ := mem_erase.mp hu
      refine mem_erase.mpr ⟨?_, ic u hu' v (mem_erase.mp hv).2⟩
      intro heq
      have hbu : b ⊆ u := heq ▸ inter_subset_left
      exact hne (eq_of_subset_of_card_le hbu (hmax u hu')).symm
    have hs : h ≤ (B.erase b).card := by
      rw [card_erase_of_mem hmem]
      omega
    obtain ⟨C, hc, hic, hcard⟩ := ih _ (erase_ssubset hmem) hi hs
    exact ⟨C, Subset.trans hc (erase_subset _ _), hic, hcard⟩

/-- The row of least cardinality through a point is contained in every such row. -/
theorem least_row (ic : IC B) (x : α) (hx : 0 < degree B x) :
    ∃ m ∈ B, x ∈ m ∧ ∀ b ∈ B, x ∈ b → m ⊆ b := by
  obtain ⟨m, hmem, hmin⟩ :=
    exists_min_image (B.filter fun b => x ∈ b) Finset.card (card_pos.mp hx)
  obtain ⟨hm, hxm⟩ := mem_filter.mp hmem
  refine ⟨m, hm, hxm, ?_⟩
  intro b hb hxb
  have hi : m ∩ b ∈ B.filter fun r => x ∈ r :=
    mem_filter.mpr ⟨ic _ hm _ hb, mem_inter.mpr ⟨hxm, hxb⟩⟩
  have he : m ∩ b = m := eq_of_subset_of_card_le inter_subset_left (hmin _ hi)
  exact he ▸ inter_subset_right

theorem rows_injective (sep : Separated B) (m : α → Finset α)
    (hm : ∀ x, x ∈ m x) (hs : ∀ x, ∀ b ∈ B, x ∈ b → m x ⊆ b) :
    Function.Injective m := by
  intro x y he
  apply sep
  ext b
  simp only [mem_filter]
  constructor
  · rintro ⟨hb, hx⟩
    exact ⟨hb, hs x b hb hx (he.symm ▸ hm y)⟩
  · rintro ⟨hb, hy⟩
    exact ⟨hb, hs y b hb hy (he ▸ hm x)⟩

/-- Take a maximal least row containing the requested point. Among the rows
through its defining point, it is the only row set aside in advance. -/
theorem select_slice [Fintype α] (ic : IC B) (lb : ∀ x, h ≤ degree B x)
    (m : α → Finset α) (hb : ∀ x, m x ∈ B) (hm : ∀ x, x ∈ m x)
    (hs : ∀ x, ∀ b ∈ B, x ∈ b → m x ⊆ b) (x : α) :
    ∃ C A : Fam α, C ⊆ B ∧ IC C ∧ C.card = h ∧ A ⊆ C ∧
      A ⊆ B \ insert ∅ (univ.image m) ∧ A.card = h - 1 ∧ ∀ b ∈ A, x ∈ b := by
  let P := univ.filter fun j => x ∈ m j
  have hp : P.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ x, hm x⟩⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image P (fun k => (m k).card) hp
  have hxj : x ∈ m j := (mem_filter.mp hj).2
  let U := B.filter fun b => j ∈ b
  have hi : IC U := by
    intro b hbu c hcu
    obtain ⟨hb', hjb⟩ := mem_filter.mp hbu
    obtain ⟨hc', hjc⟩ := mem_filter.mp hcu
    exact mem_filter.mpr ⟨ic _ hb' _ hc', mem_inter.mpr ⟨hjb, hjc⟩⟩
  obtain ⟨C, hc, hci, hcard⟩ := trim_slice hi (lb j)
  have hcB : C ⊆ B := Subset.trans hc (filter_subset _ _)
  let Z := insert (∅ : Finset α) (univ.image m)
  have hZ : C ∩ Z ⊆ {m j} := by
    intro b hbc
    obtain ⟨hbc', hbz⟩ := mem_inter.mp hbc
    have hjb := (mem_filter.mp (hc hbc')).2
    rcases mem_insert.mp hbz with rfl | him
    · exact (notMem_empty j hjb).elim
    obtain ⟨k, _, rfl⟩ := mem_image.mp him
    have hsub := hs j _ (hb k) hjb
    have hk : k ∈ P := mem_filter.mpr ⟨mem_univ k, hsub hxj⟩
    exact mem_singleton.mpr (eq_of_subset_of_card_le hsub (hmax k hk)).symm
  have hsize : h - 1 ≤ (C \ Z).card := by
    have h1 := card_le_card hZ
    rw [card_singleton] at h1
    have h2 := card_sdiff_add_card_inter C Z
    omega
  obtain ⟨A, ha, ha'⟩ := exists_subset_card_eq hsize
  have haC : A ⊆ C := Subset.trans ha sdiff_subset
  refine ⟨C, A, hcB, hci, hcard, haC, ?_, ha', ?_⟩
  · intro b hab
    exact mem_sdiff.mpr ⟨hcB (haC hab), (mem_sdiff.mp (ha hab)).2⟩
  · intro b hab
    exact hs j _ (hcB (haC hab)) (mem_filter.mp (hc (haC hab))).2 hxj

theorem slices {α : Type} [DecidableEq α] [Fintype α] [Nonempty α] {B : Fam α} {h : ℕ}
    (ic : IC B) (zero : ∅ ∈ B) (sep : Separated B)
    (hh : 2 ≤ h) (lb : ∀ x, h ≤ degree B x) :
    ∃ (R : Fam α) (C A : α → Fam α), R.card + Fintype.card α + 1 = B.card ∧
      (∀ x, C x ⊆ B) ∧ (∀ x, IC (C x)) ∧ (∀ x, (C x).card = h) ∧
      (∀ x, A x ⊆ C x) ∧ (∀ x, A x ⊆ R) ∧ (∀ x, (A x).card = h - 1) ∧
      (∀ x, ∀ b ∈ A x, x ∈ b) := by
  choose m hb hm hs using fun x => least_row ic x (lt_of_lt_of_le (by omega : 0 < h) (lb x))
  have hinj := rows_injective sep m hm hs
  let Z := insert (∅ : Finset α) (univ.image m)
  have hZ : Z ⊆ B := by
    refine insert_subset zero ?_
    intro b hmem
    obtain ⟨x, _, rfl⟩ := mem_image.mp hmem
    exact hb x
  have hn : ∅ ∉ univ.image m := by
    intro hmem
    obtain ⟨x, _, he⟩ := mem_image.mp hmem
    exact notMem_empty x (he ▸ hm x)
  have hcard : Z.card = Fintype.card α + 1 := by
    unfold Z
    rw [card_insert_of_notMem hn, card_image_of_injective _ hinj, card_univ]
  choose C A hc hi hcc ha hr hac hx using select_slice ic lb m hb hm hs
  refine ⟨B \ Z, C, A, ?_, hc, hi, hcc, ha, hr, hac, hx⟩
  rw [card_sdiff_of_subset hZ]
  have hle := card_le_card hZ
  omega

end Slope
