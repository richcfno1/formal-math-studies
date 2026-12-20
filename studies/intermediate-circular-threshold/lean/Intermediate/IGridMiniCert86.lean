import Intermediate.IGridMiniSeamCheck
namespace IGrid.SeamMini
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check86 : check 86 = true := by decide +kernel
private theorem check87 : check 87 = true := by decide +kernel
private theorem check88 : check 88 = true := by decide +kernel
private theorem check89 : check 89 = true := by decide +kernel
private theorem check90 : check 90 = true := by decide +kernel
private theorem check91 : check 91 = true := by decide +kernel

theorem batch86 (A : Nat) (lo : 86 ≤ A) (hi : A < 92) : check A = true := by
  rcases (show A=86 ∨ A=87 ∨ A=88 ∨ A=89 ∨ A=90 ∨ A=91 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
end IGrid.SeamMini
