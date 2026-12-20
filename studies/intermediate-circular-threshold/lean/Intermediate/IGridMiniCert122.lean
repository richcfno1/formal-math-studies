import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check122 : check 122 = true := by decide +kernel
private theorem check123 : check 123 = true := by decide +kernel
private theorem check124 : check 124 = true := by decide +kernel
private theorem check125 : check 125 = true := by decide +kernel
private theorem check126 : check 126 = true := by decide +kernel
private theorem check127 : check 127 = true := by decide +kernel

theorem batch122 (A : Nat) (lo : 122 ≤ A) (hi : A < 128) : check A = true := by
  rcases (show A=122 ∨ A=123 ∨ A=124 ∨ A=125 ∨ A=126 ∨ A=127 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
end IGrid.SeamMini
