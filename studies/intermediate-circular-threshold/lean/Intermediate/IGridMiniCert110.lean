import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check110 : check 110 = true := by decide +kernel
private theorem check111 : check 111 = true := by decide +kernel
private theorem check112 : check 112 = true := by decide +kernel
private theorem check113 : check 113 = true := by decide +kernel
private theorem check114 : check 114 = true := by decide +kernel
private theorem check115 : check 115 = true := by decide +kernel

theorem batch110 (A : Nat) (lo : 110 ≤ A) (hi : A < 116) : check A = true := by
  rcases (show A=110 ∨ A=111 ∨ A=112 ∨ A=113 ∨ A=114 ∨ A=115 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check114
  · exact check115
end IGrid.SeamMini
