import KalaiCounting

/-!
# A counterexample to Gil Kalai's size-increasing injection question

See the 2016 Polymath 11 discussion in Gowers, FUNC4, "A weakening of Gil’s conjecture":
https://gowers.wordpress.com/2016/02/22/func4-further-variants/

The ground set is Fin 6 × Fin 6. The union-closed family is
`Kalai.exampleFamily`. The main theorem `Kalai.kalai_false` uses actual
embeddings between subtypes. It refutes a strengthening of Frankl's
conjecture and does not refute Frankl's conjecture.
-/

/-! ## The obstructions on the remaining cells and the union-closed dual -/
namespace Kalai
open Finset

theorem offDiag (i j : I) (hne : i ≠ j) :
    (allBoards.filter fun S => (i,j) ∉ S ∧ S.card < 36).card <
    (allBoards.filter fun S => (i,j) ∈ S ∧ S.card ≤ 36).card := by
  let small := (univ : Finset Board).filter fun S => S.card ≤ 6
  have hsmall : small.card ≤ 2391496 := by
    apply (smallBound (α := V) 6).trans
    rw [show Fintype.card V = 36 by decide]
    decide +kernel
  have left : (allBoards.filter fun S => (i,j) ∉ S ∧ S.card < 36).card ≤
      (big.filter fun S => (i,j) ∉ S).card + small.card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro S hs
    obtain ⟨ha,hx,_⟩ := mem_filter.mp hs
    rcases (mem_filter.mp ha).2.2 with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hx⟩)
  have right : (big.filter fun S => (i,j) ∈ S).card ≤
      (allBoards.filter fun S => (i,j) ∈ S ∧ S.card ≤ 36).card := by
    apply card_le_card
    intro S hs
    obtain ⟨ha,hx⟩ := mem_filter.mp hs
    have h := (mem_filter.mp ha).2
    have w : S.card ≤ 36 := by
      apply (card_le_univ S).trans
      decide
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1,.inr h⟩,hx,w⟩
  have t := card_filter_add_card_filter_not (s := big) (fun S => (i,j) ∈ S)
  have m := missingCard i j hne
  have b := bigCard
  omega

def exampleFamily : Finset Board := allBoards.image fun S => Sᶜ

theorem no_larger (x : V) : ¬ Larger exampleFamily x := by
  obtain ⟨i,j⟩ := x
  by_cases h : i = j
  · subst j
    exact obstruct (diag i)
  · exact obstruct (offDiag i j h)

theorem counterexample :
    ∃ F : Finset (Finset (Fin 6 × Fin 6)), ∅ ∈ F ∧ univ ∈ F ∧
      (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) ∧
      ∀ x : Fin 6 × Fin 6, ¬ Larger F x := by
  refine ⟨exampleFamily, ?_, ?_, dual inter, no_larger⟩
  · apply mem_image.mpr
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,?_,.inr ?_⟩,compl_univ⟩
    · exact fun i _ => mem_univ _
    · exact ⟨fun i _ => mem_univ _,fun i j _ _ => mem_univ _⟩
  · apply mem_image.mpr
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_,.inl (by simp)⟩,compl_empty⟩
    intro i hi
    by_cases h : i = 0
    · subst i
      exact (notMem_empty _ (hi 1 (by decide))).elim
    · exact (notMem_empty _ (hi 0 (Ne.symm h))).elim

theorem kalai_false :
    ∃ F : Finset (Finset (Fin 6 × Fin 6)), ∅ ∈ F ∧ univ ∈ F ∧
      (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) ∧
      ¬ ∃ x : Fin 6 × Fin 6, HasInjection F x := by
  obtain ⟨F,he,hu,hc,hn⟩ := counterexample
  refine ⟨F,he,hu,hc,?_⟩
  rintro ⟨x,h⟩
  exact hn x (extend_map h)

end Kalai
