import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check62 : check 62 = true := by decide +kernel
private theorem check63 : check 63 = true := by decide +kernel
private theorem check64 : check 64 = true := by decide +kernel
private theorem check65 : check 65 = true := by decide +kernel
private theorem check66 : check 66 = true := by decide +kernel
private theorem check67 : check 67 = true := by decide +kernel

theorem batch62 (A : Nat) (lo : 62 ≤ A) (hi : A < 68) : check A = true := by
  rcases (show A=62 ∨ A=63 ∨ A=64 ∨ A=65 ∨ A=66 ∨ A=67 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
end IGrid.SeamMini
