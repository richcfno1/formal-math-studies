import RootDefs

/-! # Giving each closure fibre its prescribed total weight -/
namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

def cell (C : Finset α → Finset α) (x : Finset α) : Finset (Finset α) :=
  univ.filter fun s => C s = x

def density (C : Finset α → Finset α) (a : Finset α → ℝ) (s : Finset α) : ℝ :=
  a (C s) / (cell C (C s)).card

def gain (C : Finset α → Finset α) (s : Finset α) (i : α) : Finset α :=
  C (insert i s) \ insert i (C s)

theorem cell_mem (C : Finset α → Finset α) (x s : Finset α) :
    s ∈ cell C x ↔ C s = x := by simp [cell]

theorem cell_pos (C : Finset α → Finset α) (s : Finset α) :
    0 < ((cell C (C s)).card : ℝ) := by
  exact_mod_cast (card_pos.mpr ⟨s, (cell_mem _ _ _).mpr rfl⟩ :
    0 < (cell C (C s)).card)

end
end Trigger
