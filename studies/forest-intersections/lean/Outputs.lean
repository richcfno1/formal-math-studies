import Basics

/-! # Intersection outputs and disjoint contributions from two branches -/

namespace ForestMeet
open Finset

variable {ι : Type} [DecidableEq ι]

def outputs (A B : Model ι) : Finset (Finset ι) :=
  A.rows.biUnion fun x => B.rows.image (fun y => x ∩ y)

theorem mem_outputs {A B : Model ι} {z : Finset ι} :
    z ∈ outputs A B ↔ ∃ x ∈ A.rows, ∃ y ∈ B.rows, x ∩ y = z := by
  simp only [outputs, mem_biUnion, mem_image]

theorem outputs_comm (A B : Model ι) : outputs A B = outputs B A := by
  ext z
  rw [mem_outputs, mem_outputs]
  constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, inter_comm y x⟩

theorem out_pos {A B : Model ι} (ha : Valid A) (hb : Valid B) :
    0 < ((outputs A B).card : ℝ) := by
  have h : (outputs A B).Nonempty :=
    ⟨A.top ∩ B.top, mem_outputs.mpr ⟨_, rows_top ha, _, rows_top hb, rfl⟩⟩
  exact Nat.cast_pos.mpr (card_pos.mpr h)

theorem outputs_subset {A B C D : Model ι} (h : C.rows ⊆ A.rows) (k : D.rows ⊆ B.rows) :
    outputs C D ⊆ outputs A B := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_outputs.mp hz
  exact mem_outputs.mpr ⟨x, h hx, y, k hy, rfl⟩

theorem out_mono {A B C D : Model ι} (h : C.rows ⊆ A.rows) (k : D.rows ⊆ B.rows) :
    ((outputs C D).card : ℝ) ≤ (outputs A B).card := by
  exact Nat.cast_le.mpr (card_le_card (outputs_subset h k))

/-- The separating coordinate is absent from all outputs of the first
branch and present in every output counted in the second branch. -/
theorem out_add {A B C D E : Model ι} {i : ι}
    (hc : C.rows ⊆ A.rows) (hd : D.rows ⊆ A.rows) (he : E.rows ⊆ B.rows)
    (h0 : ∀ x ∈ C.rows, i ∉ x) (h1 : ∀ x ∈ D.rows, i ∈ x) (h2 : ∀ x ∈ E.rows, i ∈ x) :
    ((outputs C B).card : ℝ) + (outputs D E).card ≤ (outputs A B).card := by
  have hdis : Disjoint (outputs C B) (outputs D E) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x, hx, y, _, rfl⟩ := mem_outputs.mp hz
    obtain ⟨u, hu, v, hv, heq⟩ := mem_outputs.mp hz'
    have hi : i ∈ x ∩ y := heq ▸ mem_inter.mpr ⟨h1 _ hu, h2 _ hv⟩
    exact h0 _ hx (mem_inter.mp hi).1
  have hsub : outputs C B ∪ outputs D E ⊆ outputs A B :=
    union_subset (outputs_subset hc (Subset.refl _)) (outputs_subset hd he)
  rw [← Nat.cast_add, ← card_union_of_disjoint hdis]
  exact Nat.cast_le.mpr (card_le_card hsub)

end ForestMeet
