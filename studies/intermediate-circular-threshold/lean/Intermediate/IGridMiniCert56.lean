import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check56 : check 56 = true := by decide +kernel
private theorem check57 : check 57 = true := by decide +kernel
private theorem check58 : check 58 = true := by decide +kernel
private theorem check59 : check 59 = true := by decide +kernel
private theorem check60 : check 60 = true := by decide +kernel
private theorem check61 : check 61 = true := by decide +kernel

theorem batch56 (A : Nat) (lo : 56 ≤ A) (hi : A < 62) : check A = true := by
  rcases (show A=56 ∨ A=57 ∨ A=58 ∨ A=59 ∨ A=60 ∨ A=61 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
end IGrid.SeamMini
