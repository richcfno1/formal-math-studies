import Masks
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Union-closed layers indexed by sets of positions -/

namespace Capped
open Finset

abbrev Ground (J : Type) (k : ℕ) := J ⊕ ((J × Finset J) × Fin k)
abbrev Rows (J : Type) (k : ℕ) := Finset (Finset (Ground J k))

variable {J : Type} [Fintype J] [DecidableEq J] (s k : ℕ)

/-- A marker names a position. A data bit is forced on if the mask fails
to contain the full set of positions in this layer. -/
def forced (T : Finset J) : Finset (Ground J k) :=
  (T.image Sum.inl) ∪
    ((univ.filter fun p : (J × Finset J) × Fin k =>
      p.1.2.card = s ∧ ¬ T ⊆ p.1.2).image Sum.inr)

def bits (T : Finset J) : Finset (Ground J k) :=
  ((free s T) ×ˢ (univ : Finset (Fin k))).image Sum.inr

def layer (T : Finset J) : Rows J k :=
  (bits s k T).powerset.image fun B => forced s k T ∪ B

@[simp] theorem marker_forced (T : Finset J) (i : J) :
    Sum.inl i ∈ forced s k T ↔ i ∈ T := by simp [forced]

@[simp] theorem data_forced (T : Finset J) (i : J) (U : Finset J) (r : Fin k) :
    Sum.inr ((i,U),r) ∈ forced s k T ↔ U.card = s ∧ ¬ T ⊆ U := by
  simp [forced]

@[simp] theorem marker_bits (T : Finset J) (i : J) :
    Sum.inl i ∉ bits s k T := by simp [bits]

@[simp] theorem data_bits (T : Finset J) (i : J) (U : Finset J) (r : Fin k) :
    Sum.inr ((i,U),r) ∈ bits s k T ↔ i ∈ T ∧ U.card = s ∧ T ⊆ U := by
  simp [bits,free]

theorem disjoint_bits {T V : Finset J} (h : T ⊆ V) :
    Disjoint (bits s k V) (forced s k T) := by
  rw [disjoint_left]
  rintro (i | ⟨⟨i,U⟩,r⟩) hi he
  · exact marker_bits s k V i hi
  · exact ((data_forced _ _ _ _ _ _).mp he).2
      (h.trans ((data_bits _ _ _ _ _ _).mp hi).2.2)

theorem mem_layer {T : Finset J} {x : Finset (Ground J k)} :
    x ∈ layer s k T ↔ forced s k T ⊆ x ∧ x ⊆ forced s k T ∪ bits s k T := by
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ⟨subset_union_left,union_subset_union (Subset.refl _) (mem_powerset.mp hb)⟩
  · rintro ⟨hf,hu⟩
    refine mem_image.mpr ⟨x \ forced s k T,mem_powerset.mpr ?_,union_sdiff_of_subset hf⟩
    intro i hi
    exact (mem_union.mp (hu (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2

theorem bits_card (T : Finset J) : (bits s k T).card = (free s T).card * k := by
  rw [bits,card_image_of_injective _ Sum.inr_injective,card_product]
  simp

theorem layer_card (T : Finset J) :
    (layer s k T).card = 2 ^ ((free s T).card * k) := by
  rw [layer,card_image_of_injOn,card_powerset,bits_card]
  intro x hx y hy heq
  change forced s k T ∪ x = forced s k T ∪ y at heq
  have hd := disjoint_left.mp (disjoint_bits s k (Subset.refl T))
  ext i
  constructor
  · intro h
    have hi : i ∈ forced s k T ∪ y := heq ▸ mem_union_right _ h
    exact (mem_union.mp hi).resolve_left (hd (mem_powerset.mp hx h))
  · intro h
    have hi : i ∈ forced s k T ∪ x := heq.symm ▸ mem_union_right _ h
    exact (mem_union.mp hi).resolve_left (hd (mem_powerset.mp hy h))

theorem forced_union (T V : Finset J) :
    forced s k (T ∪ V) = forced s k T ∪ forced s k V := by
  ext p
  rcases p with j | ⟨⟨j,U⟩,r⟩
  · simp
  · simp only [mem_union,data_forced,union_subset_iff]
    tauto

theorem available_union (T V : Finset J) :
    forced s k (T ∪ V) ∪ bits s k (T ∪ V) =
      (forced s k T ∪ bits s k T) ∪ (forced s k V ∪ bits s k V) := by
  ext p
  rcases p with j | ⟨⟨j,U⟩,r⟩
  · simp
  · simp only [mem_union,data_forced,data_bits,union_subset_iff]
    tauto

theorem union_mem {T V : Finset J} {x y : Finset (Ground J k)}
    (hx : x ∈ layer s k T) (hy : y ∈ layer s k V) :
    x ∪ y ∈ layer s k (T ∪ V) := by
  rw [mem_layer] at hx hy ⊢
  rw [available_union,forced_union]
  exact ⟨union_subset_union hx.1 hy.1,union_subset_union hx.2 hy.2⟩

theorem tag {T : Finset J} {x : Finset (Ground J k)}
    (hx : x ∈ layer s k T) (i : J) : Sum.inl i ∈ x ↔ i ∈ T := by
  obtain ⟨h₁,h₂⟩ := (mem_layer _ _).mp hx
  exact ⟨fun hi => (marker_forced _ _ _ _).mp
    ((mem_union.mp (h₂ hi)).resolve_right (marker_bits _ _ _ _)),
    fun hi => h₁ ((marker_forced _ _ _ _).mpr hi)⟩

theorem layer_disjoint {T V : Finset J} (hne : T ≠ V) :
    Disjoint (layer s k T) (layer s k V) := by
  rw [disjoint_left]
  intro x hx hy
  exact hne (Finset.ext fun i => (tag _ _ hx i).symm.trans (tag _ _ hy i))

def layers (J : Type) [Fintype J] [DecidableEq J] (s k : ℕ) : Rows J k :=
  ((univ : Finset (Finset J)).filter Finset.Nonempty).biUnion (layer s k)

theorem layer_sub {T : Finset J} (ht : T.Nonempty) :
    layer s k T ⊆ layers J s k :=
  subset_biUnion_of_mem _ (mem_filter.mpr ⟨mem_univ T,ht⟩)

theorem layers_closed {x y : Finset (Ground J k)}
    (hx : x ∈ layers J s k) (hy : y ∈ layers J s k) : x ∪ y ∈ layers J s k := by
  obtain ⟨T,hT,hx⟩ := mem_biUnion.mp hx
  obtain ⟨V,_,hy⟩ := mem_biUnion.mp hy
  exact layer_sub s k ((mem_filter.mp hT).2.mono subset_union_left) (union_mem s k hx hy)

end Capped
