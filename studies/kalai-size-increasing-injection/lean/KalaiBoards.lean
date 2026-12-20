import KalaiMatching

/-! ## The 6 by 6 board
A row having all five off-diagonal cells must contain its diagonal cell.
A strict board also contains P × P, where P indexes the occupied diagonal.
The intersection-closed family consists of all strict boards and all
boards of size at most six satisfying just the row condition. -/
namespace Kalai
open Finset
abbrev I := Fin 6
abbrev V := I × I
abbrev Board := Finset V
def Loose (S : Board) : Prop :=
  ∀ i : I, (∀ j : I, j ≠ i → (i,j) ∈ S) → (i,i) ∈ S
def Strict (S : Board) : Prop :=
  Loose S ∧ ∀ i j : I, (i,i) ∈ S → (j,j) ∈ S → (i,j) ∈ S
instance (S : Board) : Decidable (Loose S) := by unfold Loose; infer_instance
instance (S : Board) : Decidable (Strict S) := by unfold Strict; infer_instance
def big : Finset Board := univ.filter Strict
def allBoards : Finset Board := univ.filter fun S => Loose S ∧ (S.card ≤ 6 ∨ Strict S)
end Kalai

/-! ## The obstruction at a diagonal cell -/
namespace Kalai
open Finset

theorem inter : ∀ S ∈ allBoards, ∀ T ∈ allBoards, S ∩ T ∈ allBoards := by
  intro S hS T hT
  obtain ⟨hLS, hs⟩ := (mem_filter.mp hS).2
  obtain ⟨hLT, ht⟩ := (mem_filter.mp hT).2
  have hloose : Loose (S ∩ T) := by
    intro i hi
    exact mem_inter.mpr ⟨hLS i (fun j h => (mem_inter.mp (hi j h)).1),
      hLT i (fun j h => (mem_inter.mp (hi j h)).2)⟩
  refine mem_filter.mpr ⟨mem_univ _, hloose, ?_⟩
  rcases hs with hs | hs
  · exact Or.inl ((card_le_card inter_subset_left).trans hs)
  rcases ht with ht | ht
  · exact Or.inl ((card_le_card inter_subset_right).trans ht)
  refine Or.inr ⟨hloose, ?_⟩
  intro i j hi hj
  exact mem_inter.mpr ⟨hs.2 i j (mem_inter.mp hi).1 (mem_inter.mp hj).1,
    ht.2 i j (mem_inter.mp hi).2 (mem_inter.mp hj).2⟩

theorem old_cell {i k j : I} {S : Board}
    (hne : j ≠ k) (h : (k,j) ∈ insert (i,i) S) : (k,j) ∈ S := by
  rcases mem_insert.mp h with he | hm
  · exact (hne ((congrArg Prod.snd he).trans (congrArg Prod.fst he).symm)).elim
  · exact hm

/-- Inserting the diagonal entry gives an injection. The entire row cannot be
in its image, since the remaining five cells would force the missing entry. -/
theorem diag (i : I) :
    (allBoards.filter fun S => (i,i) ∉ S ∧ S.card < 6).card <
    (allBoards.filter fun S => (i,i) ∈ S ∧ S.card ≤ 6).card := by
  let A := allBoards.filter fun S => (i,i) ∉ S ∧ S.card < 6
  let B := allBoards.filter fun S => (i,i) ∈ S ∧ S.card ≤ 6
  let f : Board → Board := fun S => insert (i,i) S
  have hcard : (A.image f).card = A.card := by
    apply card_image_iff.mpr
    intro S hs T ht he
    have he' := congrArg (fun U : Board => U.erase (i,i)) he
    change (insert (i,i) S).erase (i,i) = (insert (i,i) T).erase (i,i) at he'
    rwa [erase_insert (mem_filter.mp (show S ∈ A from hs)).2.1,
      erase_insert (mem_filter.mp (show T ∈ A from ht)).2.1] at he'
  have hsub : A.image f ⊆ B := by
    intro U hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨hS,hn,hsize⟩ := mem_filter.mp hs
    have hsmall : (f S).card ≤ 6 := by
      rw [show f S = insert (i,i) S from rfl, card_insert_of_notMem hn]
      exact hsize
    have hl : Loose (f S) := by
      intro k hk
      exact mem_insert_of_mem (((mem_filter.mp hS).2.1) k
        (fun j hj => old_cell hj (hk j hj)))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl,Or.inl hsmall⟩,
      mem_insert_self _ _,hsmall⟩
  let R : Board := univ.image (fun j : I => (i,j))
  have hr (j : I) : (i,j) ∈ R := mem_image.mpr ⟨j, mem_univ _, rfl⟩
  have hR : R ∈ B := by
    have hsize : R.card ≤ 6 := by
      have h := card_image_le (s := (univ : Finset I)) (f := fun j : I => (i,j))
      exact h.trans (by simp [I])
    have hl : Loose R := by
      intro k hk
      by_cases he : i = k
      · rw [← he]
        exact hr i
      obtain ⟨j, _, hj⟩ := mem_image.mp (hk i he)
      exact (he (congrArg Prod.fst hj)).elim
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl,Or.inl hsize⟩,hr i,hsize⟩
  have hmiss : R ∉ A.image f := by
    intro hm
    obtain ⟨S, hs, he⟩ := mem_image.mp hm
    obtain ⟨hS, hn, _⟩ := mem_filter.mp hs
    apply hn
    apply (mem_filter.mp hS).2.1 i
    intro j hj
    have hm' : (i,j) ∈ f S := he.symm ▸ hr j
    exact old_cell hj hm'
  change A.card < B.card
  rw [← hcard]
  exact card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨R,hR,hmiss⟩)

end Kalai
