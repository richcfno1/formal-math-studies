import Cube

/-! # Fibres over the largest original row in a subset of the cube -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] {V : Finset α} {B : Finset (Finset α)}

def coreRow (B : Finset (Finset α)) (y : Finset α) : Finset α :=
  (under y B).biUnion id

def basin (V : Finset α) (B : Finset (Finset α)) (x : Finset α) : Finset (Finset α) :=
  V.powerset.filter fun z => coreRow B (x ∪ z) = x ∧ Disjoint x z

theorem core_sub (B : Finset (Finset α)) (y : Finset α) : coreRow B y ⊆ y :=
  biUnion_subset.mpr fun _ hs => (mem_filter.mp hs).2

theorem sub_core {x y : Finset α} (hx : x ∈ B) (h : x ⊆ y) : x ⊆ coreRow B y :=
  fun _ hi => mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,hi⟩

theorem core_mono (B : Finset (Finset α)) {s t : Finset α} (h : s ⊆ t) :
    coreRow B s ⊆ coreRow B t := by
  refine biUnion_subset.mpr fun x hx => ?_
  obtain ⟨hxB,hxs⟩ := mem_filter.mp hx
  exact sub_core hxB (hxs.trans h)

/-- A row of maximum size below y must contain every other row below y. -/
theorem core_mem (hu : UC B) {y : Finset α} (hy : y ∈ Up V B) : coreRow B y ∈ B := by
  obtain ⟨x,hx,hxy⟩ := (mem_filter.mp hy).2
  obtain ⟨a,ha,hm⟩ := exists_max_image (under y B) card ⟨x,mem_filter.mpr ⟨hx,hxy⟩⟩
  obtain ⟨haB,hay⟩ := mem_filter.mp ha
  have he : coreRow B y = a := by
    refine Subset.antisymm (biUnion_subset.mpr ?_) (sub_core haB hay)
    intro b hb
    obtain ⟨hbB,hby⟩ := mem_filter.mp hb
    have hab : a ∪ b ∈ under y B := mem_filter.mpr ⟨hu _ haB _ hbB,union_subset hay hby⟩
    exact union_eq_left.mp (eq_of_subset_of_card_le subset_union_left (hm _ hab)).symm
  rwa [he]

theorem basin_eq {x z : Finset α} (hz : z ∈ basin V B x) :
    coreRow B (x ∪ z) = x ∧ Disjoint x z :=
  (mem_filter.mp hz).2

theorem basin_data (hb : B ⊆ V.powerset) {x : Finset α} (hx : x ∈ B) :
    (basin V B x).Nonempty ∧ basin V B x ⊆ V.powerset ∧
      ∀ z ∈ basin V B x, ∀ t : Finset α, t ⊆ z → t ∈ basin V B x := by
  refine ⟨⟨∅,mem_filter.mpr ⟨mem_powerset.mpr ((empty_subset x).trans
    (mem_powerset.mp (hb hx))),?_,by simp⟩⟩,filter_subset _ _,?_⟩
  · rw [union_empty]
    exact Subset.antisymm (core_sub B x) (sub_core hx Subset.rfl)
  · intro z hz t ht
    obtain ⟨hzV,he,hd⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp hzV)),?_,
      disjoint_left.mpr fun _ hi hj => disjoint_left.mp hd hi (ht hj)⟩
    refine Subset.antisymm ?_ (sub_core hx subset_union_left)
    have hh := core_mono B (union_subset_union (Subset.rfl : x ⊆ x) ht)
    rwa [he] at hh

/-- Enlarging the core can only remove admissible differences. -/
theorem basin_mono (hu : UC B) {y t : Finset α} (hy : y ∈ Up V B)
    (h : y ⊆ t) : basin V B (coreRow B t) ⊆ basin V B (coreRow B y) := by
  intro z hz
  obtain ⟨hzV,he,hd⟩ := mem_filter.mp hz
  have hh := core_mono B h
  have hx := sub_core (core_mem hu hy) (subset_union_left (s₂ := z))
  have hzt := core_mono B (union_subset_union hh (Subset.rfl : z ⊆ z))
  rw [he] at hzt
  refine mem_filter.mpr ⟨hzV,Subset.antisymm ?_ hx,
    disjoint_left.mpr fun _ hi => disjoint_left.mp hd (hh hi)⟩
  intro i hi
  rcases mem_union.mp (core_sub B _ hi) with hiy|hiz
  · exact hiy
  · exact (disjoint_left.mp hd (hzt hi) hiz).elim

theorem basin_sum (hb : B ⊆ V.powerset) {x : Finset α} (hx : x ∈ B)
    (f : Finset α → ℝ) :
    (∑ y ∈ (Up V B).filter (fun y => coreRow B y = x), f y) =
      ∑ z ∈ basin V B x, f (x ∪ z) := by
  have hxy {y : Finset α} (hy : y ∈ (Up V B).filter (fun y => coreRow B y = x)) :
      x ⊆ y := by
    rw [← (mem_filter.mp hy).2]
    exact core_sub _ _
  refine sum_bij' (fun y _ => y \ x) (fun z _ => x ∪ z) ?_ ?_
    (fun _ hy => union_sdiff_of_subset (hxy hy))
    (fun _ hz => union_sdiff_cancel_left (basin_eq hz).2)
    (fun _ hy => congrArg f (union_sdiff_of_subset (hxy hy)).symm)
  · intro y hy
    have hyV := (mem_filter.mp (mem_filter.mp hy).1).1
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hyV)),?_,
      disjoint_right.mpr fun _ hi => (mem_sdiff.mp hi).2⟩
    rw [union_sdiff_of_subset (hxy hy)]
    exact (mem_filter.mp hy).2
  · intro z hz
    have hzV := (mem_filter.mp hz).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,x,hx,subset_union_left⟩,(basin_eq hz).1⟩
    exact mem_powerset.mpr (union_subset (mem_powerset.mp (hb hx)) (mem_powerset.mp hzV))

end
end Trigger
