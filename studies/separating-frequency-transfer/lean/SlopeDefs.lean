import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Slope
open Finset
abbrev Fam (α : Type) := Finset (Finset α)
variable {α : Type} [DecidableEq α]

def IC (B : Fam α) : Prop := ∀ x ∈ B, ∀ y ∈ B, x ∩ y ∈ B

def degree (B : Fam α) (x : α) := (B.filter fun b => x ∈ b).card

def Separated (B : Fam α) : Prop :=
  Function.Injective (fun x : α => B.filter fun b => x ∈ b)

def Cap (q : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (B : Fam α),
    IC B → 2 ≤ B.card → ∃ x : α, (degree B x : ℝ) ≤ q * B.card

end Slope
