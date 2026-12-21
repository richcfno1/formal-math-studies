import Operations

/-!
# Deletion after a schedule of coordinate operations

Each shift and expansion permits deletion of the chosen coordinate.
Commutativity of erasure keeps all previous deletions available.
Consequently a schedule covering the ground produces downsets.
-/

namespace Orient
open Finset

variable {I J : Type} [DecidableEq I]

def Deletable (i : I) (F : Family I) : Prop :=
  ∀ x ∈ F, x.erase i ∈ F

/-- In either branch of the shift, the erased row is present afterwards. -/
theorem shift_contains_erasure (i : I) {F : Family I} {x : Finset I} (hx : x ∈ F) :
    x.erase i ∈ shift i F := by
  by_cases he : x.erase i ∈ F
  · exact mem_image.mpr ⟨x.erase i,he,by simp [lower,he]⟩
  · exact mem_image.mpr ⟨x,hx,by simp [lower,he]⟩

theorem deletable_shift (i : I) (F : Family I) : Deletable i (shift i F) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have he : (lower i F x).erase i = x.erase i := by
    unfold lower
    split <;> simp
  rw [he]
  exact shift_contains_erasure i hx

theorem deletable_expand (i : I) (F : Family I) : Deletable i (expand i F) := by
  intro z hz
  apply mem_union_right
  rcases mem_union.mp hz with h | h
  · exact mem_image_of_mem _ h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [erase_idem]
    exact mem_image_of_mem _ hx

theorem Deletable.shift_preserves {i : I} {F : Family I} (h : Deletable i F) (k : I) :
    Deletable i (shift k F) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  unfold lower
  split
  · next he =>
      have hd : (x.erase i).erase k ∈ F := by
        rw [erase_right_comm]
        exact h _ he
      exact mem_image.mpr ⟨x.erase i,h x hx,by simp [lower,hd]⟩
  · rw [erase_right_comm]
    exact shift_contains_erasure k (h x hx)

theorem Deletable.expand_preserves {i : I} {F : Family I} (h : Deletable i F) (k : I) :
    Deletable i (expand k F) := by
  intro z hz
  rcases mem_union.mp hz with he | he
  · exact mem_union_left _ (h _ he)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rw [erase_right_comm]
    exact mem_union_right _ (mem_image_of_mem _ (h x hx))

/-- It suffices for a coordinate to be deletable before the schedule
or to occur somewhere in it. The choice of designated inputs is arbitrary. -/
theorem run_deletable (F : J → Family I) (s : Schedule I J) (j : J) (i : I)
    (h : Deletable i (F j) ∨ ∃ t ∈ s, t.1 = i) :
    Deletable i (run F s j) := by
  induction s generalizing F with
  | nil => simpa [run] using h
  | cons t s ih =>
    apply ih (step t.1 t.2 F)
    rcases h with h | ⟨u,hu,he⟩
    · left
      unfold step
      split
      · exact h.shift_preserves _
      · exact h.expand_preserves _
    · rcases List.mem_cons.mp hu with rfl | hu
      · left
        rw [← he]
        unfold step
        split
        · exact deletable_shift _ _
        · exact deletable_expand _ _
      · exact Or.inr ⟨u,hu,he⟩

theorem run_down {s : Schedule I J} (F : J → Family I)
    (cover : ∀ i : I, ∃ t ∈ s, t.1 = i) (j : J) (i : I) :
    Deletable i (run F s j) :=
  run_deletable F s j i (Or.inr (cover i))

theorem all_subsets {F : Family I} (h : ∀ i, Deletable i F)
    {x y : Finset I} (hx : x ∈ F) (hy : y ⊆ x) : y ∈ F := by
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    by_cases he : x ⊆ y
    · exact (Subset.antisymm he hy) ▸ hx
    obtain ⟨i,hi,hiy⟩ := not_subset.mp he
    exact ih _ (erase_ssubset hi) (h i x hx) (subset_erase.mpr ⟨hy,hiy⟩)

end Orient
