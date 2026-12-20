import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check68 : check 68 = true := by decide +kernel
private theorem check69 : check 69 = true := by decide +kernel
private theorem check70 : check 70 = true := by decide +kernel
private theorem check71 : check 71 = true := by decide +kernel
private theorem check72 : check 72 = true := by decide +kernel
private theorem check73 : check 73 = true := by decide +kernel

theorem batch68 (A : Nat) (lo : 68 ≤ A) (hi : A < 74) : check A = true := by
  rcases (show A=68 ∨ A=69 ∨ A=70 ∨ A=71 ∨ A=72 ∨ A=73 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
end IGrid.SeamMini
