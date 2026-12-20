import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check116 : check 116 = true := by decide +kernel
private theorem check117 : check 117 = true := by decide +kernel
private theorem check118 : check 118 = true := by decide +kernel
private theorem check119 : check 119 = true := by decide +kernel
private theorem check120 : check 120 = true := by decide +kernel
private theorem check121 : check 121 = true := by decide +kernel

theorem batch116 (A : Nat) (lo : 116 ≤ A) (hi : A < 122) : check A = true := by
  rcases (show A=116 ∨ A=117 ∨ A=118 ∨ A=119 ∨ A=120 ∨ A=121 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check116
  · exact check117
  · exact check118
  · exact check119
  · exact check120
  · exact check121
end IGrid.SeamMini
