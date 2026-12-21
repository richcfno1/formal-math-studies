import Tuples
import Deletion

/-! # A mixed compression theorem for families of finite sets -/

namespace Orient
open Finset

variable {I J : Type} [DecidableEq I] [Fintype I]

/-- An expansion may be trimmed by forbidding simultaneous retention
of every tuple whose meet cannot be lowered in the original product. -/
theorem covered_step {i : I} {F G : J → Family I}
    (sub : ∀ j, G j ⊆ expand i (F j)) (cov : Covered i F G) :
    product G ⊆ shift i (product F) := by
  intro z hz
  rw [mem_shift]
  by_cases hi : i ∈ z
  · obtain ⟨y,hy,he⟩ := (mem_product _ _).mp hz
    have hold (j : J) : y j ∈ F j := retained_row (sub j (hy j)) ((he i).mp hi j)
    exact Or.inl ⟨(mem_product _ _).mpr ⟨y,hold,he⟩,cov y z hy he hi⟩
  · obtain ⟨t,ht,hdel⟩ := lift_product sub hz
    rcases erase_eq_cases hdel hi with e | e
    · subst t
      exact Or.inl ⟨ht,by rwa [erase_eq_of_notMem hi]⟩
    · exact Or.inr ⟨hi,e ▸ ht⟩

theorem step_product (i : I) (A : J → Bool) (F : J → Family I)
    (h : ∃ j, A j = true) :
    product (step i A F) ⊆ shift i (product F) := by
  obtain ⟨j,hj⟩ := h
  apply covered_step (step_sub_expand i A F)
  apply designated (step_sub_expand i A F) j
  simp [step,hj]

/-- No closure, nonemptiness or uniformity assumption on the families.
The list can omit or repeat coordinates. -/
theorem product_sub_compress (F : J → Family I) (s : Schedule I J) (h : valid s) :
    product (run F s) ⊆ compress (product F) s := by
  induction s generalizing F with
  | nil => exact Subset.rfl
  | cons t s ih =>
    have head := h t List.mem_cons_self
    have tail : valid s := fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact Subset.trans (ih (step t.1 t.2 F) tail)
      (compress_mono s (step_product _ _ F head))

theorem product_card (F : J → Family I) (s : Schedule I J) (h : valid s) :
    (product (run F s)).card ≤ (product F).card := by
  have lower := card_le_card (product_sub_compress F s h)
  rwa [compress_card] at lower

/-- Under a full schedule, every input is a downset and the entire
resulting meet product equals the collection of common rows. -/
theorem run_product_eq_common [Nonempty J] (F : J → Family I) (s : Schedule I J)
    (cover : ∀ i : I, ∃ t ∈ s, t.1 = i) :
    product (run F s) = common (run F s) := by
  apply Subset.antisymm _ (common_sub_product _)
  intro z hz
  obtain ⟨x,hx,he⟩ := (mem_product _ _).mp hz
  exact (mem_common _ _).mpr fun j =>
    all_subsets (run_down F cover j) (hx j) (fun k hk => (he k).mp hk j)

theorem common_card [Nonempty J] (F : J → Family I) (s : Schedule I J) (h : valid s) :
    (common (run F s)).card ≤ (product F).card :=
  (card_le_card (common_sub_product _)).trans (product_card F s h)

end Orient
