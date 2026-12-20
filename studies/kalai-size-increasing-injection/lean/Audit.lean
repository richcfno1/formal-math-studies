import Main

/- An independent statement of the negative answer in terms of a function
between the exact subfamilies and Function.Injective. -/
open Finset

example :
    ∃ F : Finset (Finset (Fin 6 × Fin 6)),
      ∅ ∈ F ∧ univ ∈ F ∧
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
      ∀ x : Fin 6 × Fin 6,
      ¬ ∃ f : {A : Finset (Fin 6 × Fin 6) // A ∈ F ∧ x ∉ A} →
              {B : Finset (Fin 6 × Fin 6) // B ∈ F ∧ x ∈ B},
        Function.Injective f ∧ ∀ A, A.val.card < (f A).val.card := by
  obtain ⟨F,h₀,h₁,hu,hn⟩ := Kalai.kalai_false
  refine ⟨F,h₀,h₁,hu,?_⟩
  rintro x ⟨f,hf,hcard⟩
  exact hn ⟨x,⟨f,hf⟩,hcard⟩

/- Concrete checks of P and Q. The five off-diagonal cells alone violate P.
Two diagonal cells alone satisfy P but violate Q. -/
example : ¬ Kalai.Loose {(0,1), (0,2), (0,3), (0,4), (0,5)} := by decide +kernel
example : Kalai.Loose {(0,0), (1,1)} ∧ ¬ Kalai.Strict {(0,0), (1,1)} := by decide +kernel
example : Kalai.Strict {(0,0), (0,1), (1,0), (1,1)} := by decide +kernel

#print Kalai.Larger
#print Kalai.HasInjection
#print Kalai.I
#print Kalai.V
#print Kalai.Board
#print Kalai.Loose
#print Kalai.Strict
#print Kalai.big
#print Kalai.allBoards
#print Kalai.row
#print Kalai.active
#print Kalai.choices
#print Kalai.restricted
#print Kalai.factor
#print Kalai.factorMiss
#print Kalai.total
#print Kalai.missing
#print Kalai.exampleFamily

#check Kalai.obstruct
#check Kalai.dual
#check Kalai.smallBound
#check Kalai.extend_map
#check Kalai.inter
#check Kalai.old_cell
#check Kalai.diag
#check Kalai.mem_row
#check Kalai.split_rows
#check Kalai.row_product
#check Kalai.interval
#check Kalai.card_choices
#check Kalai.card_miss
#check Kalai.checkTotal
#check Kalai.checkMissing
#check Kalai.permute
#check Kalai.bigCard
#check Kalai.missingCard
#check Kalai.offDiag
#check Kalai.no_larger
#check Kalai.counterexample
#check Kalai.kalai_false

#print axioms Kalai.obstruct
#print axioms Kalai.dual
#print axioms Kalai.smallBound
#print axioms Kalai.extend_map
#print axioms Kalai.inter
#print axioms Kalai.old_cell
#print axioms Kalai.diag
#print axioms Kalai.mem_row
#print axioms Kalai.split_rows
#print axioms Kalai.row_product
#print axioms Kalai.interval
#print axioms Kalai.card_choices
#print axioms Kalai.card_miss
#print axioms Kalai.checkTotal
#print axioms Kalai.checkMissing
#print axioms Kalai.permute
#print axioms Kalai.bigCard
#print axioms Kalai.missingCard
#print axioms Kalai.offDiag
#print axioms Kalai.no_larger
#print axioms Kalai.counterexample
#print axioms Kalai.kalai_false
