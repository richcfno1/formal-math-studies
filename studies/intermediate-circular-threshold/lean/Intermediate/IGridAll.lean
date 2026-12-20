import Intermediate.IGridBuild
import Intermediate.IGridMiniBuild
import Intermediate.IGridMiniSeamBound

namespace IGrid

/-- Both schedules are closed, with all seam obligations discharged. -/
theorem from51 (n : Nat) (hn : 51 ≤ n) :
    Intermediate.Upper n n (n-1) := by
  by_cases big : 241 ≤ n
  · exact large n big
  have sh : Grid.Shape ((n-3)/6) (n-1) (n/2+1) := by constructor <;> omega
  have bridge : MiniBridge ((n-3)/6) (n-1) (n/2+1) ((n-1)*(n/2+1)) := by
    intro k D E P mask W G H
    exact mini_seam_bound G H (W := W)
  have claim := buildMini _ _ _ bridge (by omega) sh (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at claim

end IGrid
