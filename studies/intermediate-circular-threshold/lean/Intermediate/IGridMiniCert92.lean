import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check92 : check 92 = true := by decide +kernel
private theorem check93 : check 93 = true := by decide +kernel
private theorem check94 : check 94 = true := by decide +kernel
private theorem check95 : check 95 = true := by decide +kernel
private theorem check96 : check 96 = true := by decide +kernel
private theorem check97 : check 97 = true := by decide +kernel

theorem batch92 (A : Nat) (lo : 92 ≤ A) (hi : A < 98) : check A = true := by
  rcases (show A=92 ∨ A=93 ∨ A=94 ∨ A=95 ∨ A=96 ∨ A=97 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check92
  · exact check93
  · exact check94
  · exact check95
  · exact check96
  · exact check97
end IGrid.SeamMini
