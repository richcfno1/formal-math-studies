import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check104 : check 104 = true := by decide +kernel
private theorem check105 : check 105 = true := by decide +kernel
private theorem check106 : check 106 = true := by decide +kernel
private theorem check107 : check 107 = true := by decide +kernel
private theorem check108 : check 108 = true := by decide +kernel
private theorem check109 : check 109 = true := by decide +kernel

theorem batch104 (A : Nat) (lo : 104 ≤ A) (hi : A < 110) : check A = true := by
  rcases (show A=104 ∨ A=105 ∨ A=106 ∨ A=107 ∨ A=108 ∨ A=109 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
end IGrid.SeamMini
