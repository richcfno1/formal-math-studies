import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check80 : check 80 = true := by decide +kernel
private theorem check81 : check 81 = true := by decide +kernel
private theorem check82 : check 82 = true := by decide +kernel
private theorem check83 : check 83 = true := by decide +kernel
private theorem check84 : check 84 = true := by decide +kernel
private theorem check85 : check 85 = true := by decide +kernel

theorem batch80 (A : Nat) (lo : 80 ≤ A) (hi : A < 86) : check A = true := by
  rcases (show A=80 ∨ A=81 ∨ A=82 ∨ A=83 ∨ A=84 ∨ A=85 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
end IGrid.SeamMini
