import Intermediate.IGridSeamMask
namespace IGrid.Local

set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem check128 : test 128 = true := by decide +kernel
private theorem check129 : test 129 = true := by decide +kernel
private theorem check130 : test 130 = true := by decide +kernel
private theorem check131 : test 131 = true := by decide +kernel
private theorem check132 : test 132 = true := by decide +kernel
private theorem check133 : test 133 = true := by decide +kernel

theorem test_base (A : Nat) (lo : 128 ≤ A) (hi : A < 134) : test A = true := by
  rcases (show A=128 ∨ A=129 ∨ A=130 ∨ A=131 ∨ A=132 ∨ A=133 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact check128
  · exact check129
  · exact check130
  · exact check131
  · exact check132
  · exact check133

end IGrid.Local
