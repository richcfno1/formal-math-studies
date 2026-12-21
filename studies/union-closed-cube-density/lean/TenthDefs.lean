import Transfer

/-! # Two levels and the square fibres -/
namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α]

def lowSet (V : Finset α) (B : Finset (Finset α)) (k : ℕ) : Finset (Finset α) :=
  (Up V B).filter fun y => (basin V B (coreRow B y)).card ≤ k

def squareSet (V : Finset α) (B : Finset (Finset α)) : Finset (Finset α) :=
  (Up V B).filter fun y => ∃ A ∈ V.powerset, A.card = 2 ∧
    basin V B (coreRow B y) = A.powerset

def col (B : Finset (Finset α)) (i : α) : ℝ :=
  ((B.filter fun x => i ∈ x).card:ℝ)

end
end Trigger
