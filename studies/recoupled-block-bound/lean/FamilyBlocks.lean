import Prices

/-! # Encoding union-closed families by blocks of columns -/

namespace BlockBound

open Finset

def UC {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F

def touches {α I : Type} [DecidableEq I] (g : α → I) (F : Finset (Finset α))
    (x : ↥F) : Finset I :=
  x.val.image g

/-- Store the actual points of each block. Union preserves their contents
when the other input misses that block. -/
def contents {α I : Type} [DecidableEq α] [DecidableEq I] (g : α → I) (F : Finset (Finset α))
    (x : ↥F) (i : I) : Finset α := x.val.filter fun a => g a = i

theorem block_data {α I : Type} [DecidableEq α] [DecidableEq I] [Fintype I]
    {F : Finset (Finset α)} (uc : UC F) (g : α → I) :
    let f := contents g F
    ∃ op : ↥F → ↥F → ↥F, Function.Injective f ∧
      (∀ x y, touches g F (op x y) = touches g F x ∪ touches g F y) ∧
      (∀ x y i, i ∉ touches g F y → f (op x y) i = f x i) ∧
      (∀ x y i, i ∉ touches g F x → f (op x y) i = f y i) := by
  intro f
  let op (x y : ↥F) : ↥F := ⟨x.val ∪ y.val, uc _ x.property _ y.property⟩
  have hit (x : ↥F) (a : α) : a ∈ f x (g a) ↔ a ∈ x.val := by
    simp only [f, contents, mem_filter, and_true]
  have miss (x : ↥F) (i : I) (hi : i ∉ touches g F x) : f x i = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro a ha he
    exact hi (mem_image.mpr ⟨a, ha, he⟩)
  have join (x y : ↥F) (i : I) : f (op x y) i = f x i ∪ f y i :=
    filter_union _ _ _
  refine ⟨op, ?_, fun x y => image_union _ _, ?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    ext a
    rw [← hit, ← hit y, he]
  · intro x y i hi
    rw [join, miss y i hi, union_empty]
  · intro x y i hi
    rw [join, miss x i hi, empty_union]
end BlockBound
