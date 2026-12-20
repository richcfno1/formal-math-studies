import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check98 : check 98 = true := by decide +kernel
private theorem check99 : check 99 = true := by decide +kernel
private theorem check100 : check 100 = true := by decide +kernel
private theorem check101 : check 101 = true := by decide +kernel
private theorem check102 : check 102 = true := by decide +kernel
private theorem check103 : check 103 = true := by decide +kernel

theorem batch98 (A : Nat) (lo : 98 ≤ A) (hi : A < 104) : check A = true := by
  rcases (show A=98 ∨ A=99 ∨ A=100 ∨ A=101 ∨ A=102 ∨ A=103 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103
end IGrid.SeamMini
