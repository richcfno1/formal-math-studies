import TenthDefs

/-! # Harris's inequality in counting form for two upper families -/

namespace Trigger
open Finset
variable {α : Type} [LinearOrder α] {V : Finset α} {i : α}
  {E F : Finset (Finset α)}

/-- The sections of an upper family are nested upper families. -/
theorem harris_sections (hi : i ∉ V) (he : E ⊆ (insert i V).powerset)
    (hu : upperOn (insert i V) E) :
    let L := V.powerset.filter fun s => s ∈ E
    let H := V.powerset.filter fun s => insert i s ∈ E
    upperOn V L ∧ upperOn V H ∧ L ⊆ H ∧ (E.card : ℝ) = L.card + (H.card : ℝ) := by
  let L := V.powerset.filter fun s => s ∈ E
  let H := V.powerset.filter fun s => insert i s ∈ E
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs t ht hst
    exact mem_filter.mpr ⟨ht,hu _ (mem_filter.mp hs).2 _
      (mem_powerset.mpr ((mem_powerset.mp ht).trans (subset_insert i V))) hst⟩
  · intro s hs t ht hst
    exact mem_filter.mpr ⟨ht,hu _ (mem_filter.mp hs).2 _
      (mem_powerset.mpr (insert_subset_insert i (mem_powerset.mp ht)))
      (insert_subset_insert i hst)⟩
  · intro s hs
    obtain ⟨hv,h⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hv,hu _ h _ (mem_powerset.mpr
      (insert_subset_insert i (mem_powerset.mp hv))) (subset_insert i s)⟩
  · have eq : E = L ∪ H.image (insert i) := by
      ext s
      rw [mem_union]
      constructor
      · intro hs
        have h := subset_insert_iff.mp (mem_powerset.mp (he hs))
        by_cases his : i ∈ s
        · exact .inr (mem_image.mpr ⟨s.erase i,mem_filter.mpr
            ⟨mem_powerset.mpr h,by rwa [insert_erase his]⟩,insert_erase his⟩)
        · rw [erase_eq_of_notMem his] at h
          exact .inl (mem_filter.mpr ⟨mem_powerset.mpr h,hs⟩)
      · rintro (hs | hs)
        · exact (mem_filter.mp hs).2
        · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
          exact (mem_filter.mp ht).2
    have eq' := (edge_mass hi (show L ⊆ V.powerset from filter_subset _ _)
      (show H ⊆ V.powerset from filter_subset _ _)).1
    exact_mod_cast (congrArg card eq).trans eq'

theorem harris_cube (he : E ⊆ V.powerset) (hf : F ⊆ V.powerset)
    (hu : upperOn V E) (hv : upperOn V F) :
    (E.card : ℝ) * F.card ≤ (2 : ℝ)^V.card * (E ∩ F).card := by
  induction V using Finset.induction_on generalizing E F with
  | empty =>
    have hm : E = ∅ ∨ E = {∅} := by
      rw [powerset_empty] at he
      exact subset_singleton_iff.mp he
    have hn : F = ∅ ∨ F = {∅} := by
      rw [powerset_empty] at hf
      exact subset_singleton_iff.mp hf
    rcases hm with rfl|rfl <;> rcases hn with rfl|rfl <;> simp
  | insert i V hi ih =>
    let L (G : Finset (Finset α)) := V.powerset.filter fun s => s ∈ G
    let H (G : Finset (Finset α)) := V.powerset.filter fun s => insert i s ∈ G
    have hiu : upperOn (insert i V) (E ∩ F) := by
      intro s hs t ht hst
      obtain ⟨a,b⟩ := mem_inter.mp hs
      exact mem_inter.mpr ⟨hu _ a _ ht hst,hv _ b _ ht hst⟩
    obtain ⟨hl,hh,hlh,hE⟩ := harris_sections hi he hu
    obtain ⟨gl,gh,glh,hF⟩ := harris_sections hi hf hv
    have hI := (harris_sections hi (inter_subset_left.trans he) hiu).2.2.2
    have hLl : L (E ∩ F) = L E ∩ L F := by ext; simp [L,and_assoc,and_left_comm]
    have hHh : H (E ∩ F) = H E ∩ H F := by ext; simp [H,and_assoc,and_left_comm]
    change ((E ∩ F).card : ℝ) = (L (E ∩ F)).card + ((H (E ∩ F)).card : ℝ) at hI
    rw [hLl,hHh] at hI
    have low := ih (show L E ⊆ V.powerset from filter_subset _ _)
      (show L F ⊆ V.powerset from filter_subset _ _) hl gl
    have high := ih (show H E ⊆ V.powerset from filter_subset _ _)
      (show H F ⊆ V.powerset from filter_subset _ _) hh gh
    have le : ((L E).card : ℝ) ≤ (H E).card := by exact_mod_cast card_le_card hlh
    have lf : ((L F).card : ℝ) ≤ (H F).card := by exact_mod_cast card_le_card glh
    rw [card_insert_of_notMem hi,pow_succ,hE,hF,hI]
    change (((L E).card:ℝ) + (H E).card) * ((L F).card + ((H F).card:ℝ)) ≤ _
    linarith only [low,high,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr lf)]

theorem up_upper (V : Finset α) (E : Finset (Finset α)) : upperOn V (Up V E) := by
  intro s hs t ht hst
  obtain ⟨x,hx,hxs⟩ := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨ht,x,hx,hxs.trans hst⟩

end Trigger
