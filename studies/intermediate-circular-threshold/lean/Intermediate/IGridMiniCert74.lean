import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check74 : check 74 = true := by decide +kernel
private theorem check75 : check 75 = true := by decide +kernel
private theorem check76 : check 76 = true := by decide +kernel
private theorem check77 : check 77 = true := by decide +kernel
private theorem check78 : check 78 = true := by decide +kernel
private theorem check79 : check 79 = true := by decide +kernel

theorem batch74 (A : Nat) (lo : 74 ≤ A) (hi : A < 80) : check A = true := by
  rcases (show A=74 ∨ A=75 ∨ A=76 ∨ A=77 ∨ A=78 ∨ A=79 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
end IGrid.SeamMini
