import Project

namespace Capped.Symmetric
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] (s : ℕ)

/-- In a singleton layer one can either force the first bit or write it
directly, leaving the second bit off. -/
theorem separates (_h : Fintype.card J = 2*s) (_hs : 2 ≤ s) :
    Separates (reduced J s (reps s)) := by
  intro p q hne
  let U := p.val.1.2
  let V := q.val.1.2
  have hu : U.card = s := p.property.1
  have hv : V.card = s := q.property.1
  have choose : ∃ j ∈ V, j = p.val.1.1 ∨ j ∉ U := by
    by_cases hsub : V ⊆ U
    · have he := eq_of_subset_of_card_le hsub (by omega)
      exact ⟨p.val.1.1, he.symm ▸ (show p.val.1.1 ∈ U from p.property.2), Or.inl rfl⟩
    · obtain ⟨j,hj,hj'⟩ := not_subset.mp hsub
      exact ⟨j,hj,Or.inr hj'⟩
  obtain ⟨j,hj,hjp⟩ := choose
  let y : Ground J (reps s) := Sum.inr p.val
  have hy : y ∈ forced s (reps s) {j} ∪ bits s (reps s) {j} := by
    rcases hjp with hjp | hjp
    · apply mem_union_right
      exact (data_bits _ _ _ _ _ _).mpr
        ⟨mem_singleton.mpr hjp.symm, hu, singleton_subset_iff.mpr (hjp.symm ▸ p.property.2)⟩
    · apply mem_union_left
      exact (data_forced _ _ _ _ _ _).mpr ⟨hu, fun hh => hjp (singleton_subset_iff.mp hh)⟩
  let x := forced s (reps s) {j} ∪ {y}
  have hx : x ∈ layer s (reps s) {j} :=
    (mem_layer _ _).mpr ⟨subset_union_left,union_subset subset_union_left (singleton_subset_iff.mpr hy)⟩
  refine ⟨project s (reps s) x, mem_image.mpr ⟨x,primary_sub _ _ hx,rfl⟩,
    (mem_project _ _ _ _).mpr (mem_union_right _ (mem_singleton_self y)), ?_⟩
  intro hq
  rcases mem_union.mp ((mem_project _ _ _ _).mp hq) with hq | hq
  · exact ((data_forced _ _ _ _ _ _).mp hq).2 (singleton_subset_iff.mpr hj)
  · exact hne (Subtype.ext (Sum.inr.inj (mem_singleton.mp hq).symm))

/-- A mask containing j but excluding l has a bit that the first layer
keeps off while the second layer forces it on. -/
theorem proj_disjoint (h : Fintype.card J = 2*s) (hs : 2 ≤ s) (j l : J) (hne : j ≠ l) :
    Disjoint ((primary s j).image (project s (reps s)))
      ((primary s l).image (project s (reps s))) := by
  have hsub : {j} ⊆ (univ : Finset J).erase l :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨hne,mem_univ j⟩)
  obtain ⟨U,hj,hl,hu⟩ := exists_subsuperset_card_eq (n := s) hsub
    (by rw [card_singleton]; omega)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,h]; omega)
  obtain ⟨i,hi,hi'⟩ := exists_mem_ne (s := U) (by omega) j
  have hl' : ¬ {l} ⊆ U := fun hh => notMem_erase l univ (hl (singleton_subset_iff.mp hh))
  let r : Fin (reps s) := ⟨0, by unfold reps; positivity⟩
  let p : Point J s (reps s) := ⟨((i,U),r),hu,hi⟩
  apply disjoint_left.mpr
  intro z hx' hy'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hx'
  obtain ⟨y,hy,he⟩ := mem_image.mp hy'
  have hp : p ∈ project s (reps s) y :=
    (mem_project s (reps s) y p).mpr (((mem_layer s (reps s)).mp hy).1
      ((data_forced s (reps s) {l} i U r).mpr ⟨hu,hl'⟩))
  rw [he] at hp
  have hh := ((mem_layer s (reps s)).mp hx).2 ((mem_project s (reps s) x p).mp hp)
  rcases mem_union.mp hh with hf | hb
  · exact ((data_forced s (reps s) {j} i U r).mp hf).2 hj
  · exact hi' (mem_singleton.mp ((data_bits s (reps s) {j} i U r).mp hb).1)

end Capped.Symmetric
