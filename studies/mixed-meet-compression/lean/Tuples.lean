import Shifts

/-! # Lifting a tuple of new rows to the previous set systems -/

namespace Orient
open Finset
variable {I J : Type} [DecidableEq I]

theorem mem_expand (i : I) (F : Family I) (z : Finset I) :
    z ∈ expand i F ↔ z ∈ F ∨ ∃ x ∈ F, x.erase i = z := by
  simp [expand]

theorem shift_sub_expand (i : I) (F : Family I) :
    shift i F ⊆ expand i F := by
  intro z hz
  rw [mem_expand]
  rcases (mem_shift _ _ _).mp hz with h | ⟨hi,hz⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨_,hz,erase_insert hi⟩

theorem step_sub_expand (i : I) (A : J → Bool) (F : J → Family I) (j : J) :
    step i A F j ⊆ expand i (F j) := by
  unfold step
  split
  · exact shift_sub_expand i (F j)
  · exact Subset.rfl

theorem expand_lift {i : I} {F : Family I} {z : Finset I}
    (h : z ∈ expand i F) : ∃ x ∈ F, x.erase i = z.erase i := by
  rcases (mem_expand _ _ _).mp h with hz | ⟨x,hx,rfl⟩
  · exact ⟨z,hz,rfl⟩
  · exact ⟨x,hx,by simp⟩

theorem retained_row {i : I} {F : Family I} {z : Finset I}
    (h : z ∈ expand i F) (hi : i ∈ z) : z ∈ F := by
  rcases (mem_expand _ _ _).mp h with hz | ⟨x,_,rfl⟩
  · exact hz
  · exact False.elim (notMem_erase _ _ hi)

theorem erase_eq_cases {i : I} {x z : Finset I}
    (he : x.erase i = z.erase i) (hi : i ∉ z) :
    x = z ∨ x = insert i z := by
  rw [erase_eq_of_notMem hi] at he
  by_cases h : i ∈ x
  · exact Or.inr (by rw [← he,insert_erase h])
  · exact Or.inl (by rw [erase_eq_of_notMem h] at he; exact he)

variable [Fintype I]

omit [DecidableEq I] in
theorem mem_product (F : J → Family I) (z : Finset I) :
    z ∈ product F ↔ ∃ x : J → Finset I, (∀ j, x j ∈ F j) ∧ IsMeet x z := by
  classical
  simp [product]

omit [DecidableEq I] in
theorem mem_common (F : J → Family I) (z : Finset I) :
    z ∈ common F ↔ ∀ j, z ∈ F j := by
  classical
  simp [common]

omit [DecidableEq I] in
theorem common_sub_product [Nonempty J] (F : J → Family I) :
    common F ⊆ product F := by
  intro z hz
  rw [mem_product]
  refine ⟨fun _ => z,(mem_common _ _).mp hz,fun i => ?_⟩
  exact ⟨fun h _ => h,fun h => h (Classical.arbitrary J)⟩

theorem lift_product {i : I} {F G : J → Family I} {z : Finset I}
    (sub : ∀ j, G j ⊆ expand i (F j)) (h : z ∈ product G) :
    ∃ t ∈ product F, t.erase i = z.erase i := by
  classical
  obtain ⟨y,hy,hz⟩ := (mem_product _ _).mp h
  have aux := fun j => expand_lift (sub j (hy j))
  let x := fun j => Classical.choose (aux j)
  have hx := fun j => (Classical.choose_spec (aux j)).1
  have he (j) : (x j).erase i = (y j).erase i := (Classical.choose_spec (aux j)).2
  let t := univ.filter (fun k => ∀ j, k ∈ x j)
  have ht : IsMeet x t := by
    intro k
    simp [t]
  refine ⟨t,(mem_product _ _).mpr ⟨x,hx,ht⟩,?_⟩
  ext k
  by_cases e : k = i
  · simp [e]
  · have hxy : ∀ j, k ∈ x j ↔ k ∈ y j := by
      intro j
      have h₁ : k ∈ (x j).erase i ↔ k ∈ (y j).erase i := by rw [he]
      simpa [mem_erase,e] using h₁
    simp only [mem_erase,ht k,hz k,hxy]

/-- If all new rows contain i, their meet with i erased must be available
before the operation. This permits assigning responsibility row by row. -/
def Covered (i : I) (F G : J → Family I) : Prop :=
  ∀ (y : J → Finset I) (z : Finset I), (∀ j, y j ∈ G j) →
    IsMeet y z → i ∈ z → z.erase i ∈ product F

theorem designated {i : I} {F G : J → Family I}
    (sub : ∀ j, G j ⊆ expand i (F j)) (j₀ : J)
    (at₀ : G j₀ ⊆ shift i (F j₀)) : Covered i F G := by
  classical
  intro y z hy hz hi
  have has := (hz i).mp hi
  let x := fun j => if j = j₀ then (y j).erase i else y j
  have hx : ∀ j, x j ∈ F j := by
    intro j
    by_cases e : j = j₀
    · subst j
      have h₀ := (mem_shift _ _ _).mp (at₀ (hy j₀))
      rw [show x j₀ = (y j₀).erase i from ite_eq_left rfl]
      exact (h₀.resolve_right (fun h => h.1 (has j₀))).2
    · simpa [x,e] using retained_row (sub j (hy j)) (has j)
  rw [mem_product]
  refine ⟨x,hx,fun k => ?_⟩
  rw [mem_erase,hz k]
  constructor
  · rintro ⟨hne,h⟩ j
    unfold x
    split
    · exact mem_erase.mpr ⟨hne,h j⟩
    · exact h j
  · intro h
    constructor
    · intro e
      subst k
      have h₀ := h j₀
      simp [x] at h₀
    · intro j
      have hj := h j
      unfold x at hj
      split at hj
      · exact (mem_erase.mp hj).2
      · exact hj

end Orient
