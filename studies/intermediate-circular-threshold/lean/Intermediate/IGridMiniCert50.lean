import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check50 : check 50 = true := by decide +kernel
private theorem check51 : check 51 = true := by decide +kernel
private theorem check52 : check 52 = true := by decide +kernel
private theorem check53 : check 53 = true := by decide +kernel
private theorem check54 : check 54 = true := by decide +kernel
private theorem check55 : check 55 = true := by decide +kernel

theorem batch50 (A : Nat) (lo : 50 ≤ A) (hi : A < 56) : check A = true := by
  rcases (show A=50 ∨ A=51 ∨ A=52 ∨ A=53 ∨ A=54 ∨ A=55 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
end IGrid.SeamMini
