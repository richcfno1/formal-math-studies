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
theorem block_data {α I : Type} [DecidableEq α] [DecidableEq I] [Fintype I]
    {F : Finset (Finset α)} (uc : UC F) (g : α → I) :
    ∃ (f : ↥F → I → Finset α) (op : ↥F → ↥F → ↥F), Function.Injective f ∧
      (∀ x y, touches g F (op x y) = touches g F x ∪ touches g F y) ∧
      (∀ x y i, i ∉ touches g F y → f (op x y) i = f x i) ∧
      (∀ x y i, i ∉ touches g F x → f (op x y) i = f y i) := by
  let f (x : ↥F) (i : I) := x.val.filter fun a => g a = i
  let op (x y : ↥F) : ↥F := ⟨x.val ∪ y.val, uc _ x.property _ y.property⟩
  have hit (x : ↥F) (a : α) : a ∈ f x (g a) ↔ a ∈ x.val := by
    simp only [f, mem_filter, and_true]
  have miss (x : ↥F) (i : I) (hi : i ∉ touches g F x) : f x i = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro a ha he
    exact hi (mem_image.mpr ⟨a, ha, he⟩)
  have join (x y : ↥F) (i : I) : f (op x y) i = f x i ∪ f y i :=
    filter_union _ _ _
  refine ⟨f, op, ?_, fun x y => image_union _ _, ?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    ext a
    rw [← hit, ← hit y, he]
  · intro x y i hi
    rw [join, miss y i hi, union_empty]
  · intro x y i hi
    rw [join, miss x i hi, empty_union]

variable {α : Type} [DecidableEq α] [Fintype α]

/-- All columns whose occurrence sets are maximal under inclusion.
Equal occurrence sets are allowed. -/
def maximal (F : Finset (Finset α)) : Finset α :=
  univ.filter fun x => ∀ y : α, (F.filter fun b => x ∈ b) ⊆ (F.filter fun b => y ∈ b) →
    (F.filter fun b => y ∈ b) ⊆ (F.filter fun b => x ∈ b)

theorem maximal_above (F : Finset (Finset α)) (x : α) :
    ∃ i : ↥(maximal F), (F.filter fun b => x ∈ b) ⊆ (F.filter fun b => i.val ∈ b) ∧
      (x ∈ maximal F → i.val = x) := by
  by_cases hx : x ∈ maximal F
  · exact ⟨⟨x, hx⟩, Subset.rfl, fun _ => rfl⟩
  let col (y : α) := F.filter fun b => y ∈ b
  let D := univ.filter fun y => col x ⊆ col y
  have hd : D.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ x, Subset.rfl⟩⟩
  obtain ⟨i, hi, hm⟩ := exists_max_image D (fun y => (col y).card) hd
  have hxi : col x ⊆ col i := (mem_filter.mp hi).2
  have hmax : i ∈ maximal F := by
    refine mem_filter.mpr ⟨mem_univ i, ?_⟩
    intro y hiy
    have hy : y ∈ D := mem_filter.mpr ⟨mem_univ y, Subset.trans hxi hiy⟩
    exact (eq_of_subset_of_card_le hiy (hm y hy)).symm.subset
  exact ⟨⟨i, hmax⟩, hxi, fun h => (hx h).elim⟩

/-- A maximal column is assigned to itself, so the set of blocks met by
a row is exactly its restriction to the maximal columns. -/
theorem maximal_projection {F : Finset (Finset α)}
    (half : ∀ x : α, 2 * (F.filter fun b => x ∈ b).card ≤ F.card) :
    ∃ g : α → ↥(maximal F), (∀ b i, i ∈ touches g F b ↔ i.val ∈ b.val) ∧
      Sparse (touches g F) := by
  choose g hsub hfix using maximal_above F
  have hits (b : ↥F) (i : ↥(maximal F)) : i ∈ touches g F b ↔ i.val ∈ b.val := by
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp (hsub a (mem_filter.mpr ⟨b.property, ha⟩))).2
    · intro hi
      exact mem_image.mpr ⟨i.val, hi, Subtype.ext (hfix _ i.property)⟩
  refine ⟨g, hits, ?_⟩
  intro i
  rw [Fintype.card_coe]
  apply le_trans _ (half i.val)
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn Subtype.val ?_ (Set.injOn_of_injective Subtype.val_injective)
  intro b hb
  exact mem_filter.mpr ⟨b.property, (hits b i).mp (mem_filter.mp hb).2⟩

theorem sparse_blocks {F : Finset (Finset α)}
    (half : ∀ x : α, 2 * (F.filter fun b => x ∈ b).card ≤ F.card) :
    ∃ g : α → ↥(maximal F), Sparse (touches g F) := by
  obtain ⟨g, _, hs⟩ := maximal_projection half
  exact ⟨g, hs⟩

/-- The two-point cube has two maximal columns, both tight. -/
theorem block_sanity :
    let F := (univ : Finset (Fin 2)).powerset
    F.card = 4 ∧ UC F ∧ (maximal F).card = 2 ∧ Sparse (touches id F) := by
  dsimp only [UC, Sparse]
  decide

end BlockBound
