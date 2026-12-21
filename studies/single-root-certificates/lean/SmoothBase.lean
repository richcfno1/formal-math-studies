import Model

/-! # Sums of positive differences on the Boolean cube -/

namespace Trigger

open Finset
noncomputable section

variable {α : Type} [LinearOrder α]

def jump (V : Finset α) (f : Finset α → ℝ) (i : α) : ℝ :=
  ∑ s ∈ (V.erase i).powerset, max (f (insert i s) - f s) 0

end
end Trigger
