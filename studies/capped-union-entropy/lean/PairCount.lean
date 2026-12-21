import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Counting input pairs with prescribed union

On retained coordinates neither fixed part contributes, and the two
free parts are disjoint. The prescribed union therefore tells us each
input on the retained coordinates. We need only record the remaining
free coordinates of both inputs.
-/

namespace Capped
open Finset

theorem recover {I : Type} [DecidableEq I]
    {U V A B D x y x' y' : Finset I}
    (hx : x ⊆ U ∪ A) (hx' : U ⊆ x') (hy' : y' ⊆ V ∪ B)
    (hab : Disjoint A B) (hv : Disjoint D V)
    (he : x ∪ y = x' ∪ y') (ht : x ∩ (A \ D) = x' ∩ (A \ D)) :
    x ⊆ x' := by
  intro i hi
  rcases mem_union.mp (hx hi) with h | h
  · exact hx' h
  by_cases hD : i ∈ D
  · have hz : i ∈ x' ∪ y' := he ▸ mem_union.mpr (Or.inl hi)
    rcases mem_union.mp hz with hh | hh
    · exact hh
    rcases mem_union.mp (hy' hh) with hv' | hb
    · exact (disjoint_left.mp hv hD hv').elim
    · exact (disjoint_left.mp hab h hb).elim
  · have ht' : i ∈ x ∩ (A \ D) := mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨h,hD⟩⟩
    rw [ht] at ht'
    exact (mem_inter.mp ht').1

/-- Each prescribed union leaves at most one pair per assignment to
the free coordinates outside D. -/
theorem pair_count {I : Type} [DecidableEq I]
    (F G : Finset (Finset I)) (U V A B D : Finset I)
    (hf : ∀ x ∈ F, U ⊆ x ∧ x ⊆ U ∪ A)
    (hg : ∀ y ∈ G, V ⊆ y ∧ y ⊆ V ∪ B)
    (hab : Disjoint A B) (hd : D ⊆ A ∪ B) (hu : Disjoint D U) (hv : Disjoint D V)
    (z : Finset I) :
    (((F ×ˢ G).filter fun p => p.1 ∪ p.2 = z).card * 2^D.card) ≤ 2^A.card * 2^B.card := by
  let P := (F ×ˢ G).filter fun p => p.1 ∪ p.2 = z
  let f (p : Finset I × Finset I) := (p.1 ∩ (A \ D), p.2 ∩ (B \ D))
  have he : P.card ≤ ((A \ D).powerset ×ˢ (B \ D).powerset).card := by
    apply card_le_card_of_injOn f
    · intro p _
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩
    · intro p hp r hr hpr
      obtain ⟨hp,hpz⟩ := mem_filter.mp hp
      obtain ⟨hr,hrz⟩ := mem_filter.mp hr
      obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
      obtain ⟨hr₁,hr₂⟩ := mem_product.mp hr
      have h₁ := hf _ hp₁
      have h₂ := hg _ hp₂
      have h₃ := hf _ hr₁
      have h₄ := hg _ hr₂
      have he := hpz.trans hrz.symm
      have he' : p.2 ∪ p.1 = r.2 ∪ r.1 := by rw [union_comm, he, union_comm]
      have hx : p.1 ∩ (A \ D) = r.1 ∩ (A \ D) := congrArg Prod.fst hpr
      have hy : p.2 ∩ (B \ D) = r.2 ∩ (B \ D) := congrArg Prod.snd hpr
      exact Prod.ext
        (Subset.antisymm (recover h₁.2 h₃.1 h₄.2 hab hv he hx)
          (recover h₃.2 h₁.1 h₂.2 hab hv he.symm hx.symm))
        (Subset.antisymm (recover h₂.2 h₄.1 h₃.2 hab.symm hu he' hy)
          (recover h₄.2 h₂.1 h₁.2 hab.symm hu he'.symm hy.symm))
  rw [card_product,card_powerset,card_powerset] at he
  have hd' : Disjoint (A ∩ D) (B ∩ D) :=
    disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left hab)
  have hcard : (A ∩ D).card + (B ∩ D).card = D.card := by
    rw [← card_union_of_disjoint hd', ← union_inter_distrib_right, inter_eq_right.mpr hd]
  have h₁ := card_sdiff_add_card_inter A D
  have h₂ := card_sdiff_add_card_inter B D
  refine (Nat.mul_le_mul_right (2^D.card) he).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  exact le_of_eq (congrArg (fun t : ℕ => 2^t) (by omega))

end Capped
