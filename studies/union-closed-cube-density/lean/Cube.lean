import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! # Families on finite cubes -/
namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α]

def UC (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F

def Up (V : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  V.powerset.filter fun s => ∃ t ∈ F, t ⊆ s

def mass (V : Finset α) (F : Finset (Finset α)) : ℝ :=
  ∑ x ∈ F, (2 * (x.card : ℝ) - (V.card : ℝ))

def under (V : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  F.filter fun s => s ⊆ V

def link (F : Finset (Finset α)) (j : α) : Finset (Finset α) :=
  (F.filter fun s => j ∈ s).image fun s => s.erase j

def tiny (V : Finset α) (F : Finset (Finset α)) : Prop :=
  3 * ((Up V F).card : ℝ) < (2 : ℝ) ^ V.card

def Thin (F : Finset (Finset α)) : Prop :=
  ∀ V : Finset α, V.Nonempty → ∃ j ∈ V, tiny (V.erase j) (link (under V F) j)

def Scarce (F : Finset (Finset α)) : Prop :=
  ∀ i : α, 2 * (F.filter fun s => i ∈ s).card < F.card

def profile : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => let y := min x ((2 : ℝ) ^ (n+1) - x)
                y + profile n y

end
end Trigger
