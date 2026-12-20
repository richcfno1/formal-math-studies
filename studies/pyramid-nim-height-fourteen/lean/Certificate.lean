import Parallel
import Data

namespace Pyramid
noncomputable section

def rem : Nat → Nat
  | 0 => valid 28 14
  | g+1 => rem g ^^^ color g

def Check (g : Nat) : Prop :=
  color g = rem g ^^^ (rem g &&& pre 28 (color g))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked0 : Check 0 := by unfold Check; decide +kernel

theorem checked1 : Check 1 := by unfold Check; decide +kernel

theorem checked2 : Check 2 := by unfold Check; decide +kernel

theorem checked3 : Check 3 := by unfold Check; decide +kernel

theorem checked4 : Check 4 := by unfold Check; decide +kernel

theorem checked5 : Check 5 := by unfold Check; decide +kernel

theorem checked6 : Check 6 := by unfold Check; decide +kernel

theorem checked7 : Check 7 := by unfold Check; decide +kernel

theorem checked8 : Check 8 := by unfold Check; decide +kernel

theorem checked9 : Check 9 := by unfold Check; decide +kernel

theorem checked10 : Check 10 := by unfold Check; decide +kernel

theorem classified : ∀ g : Fin 11, Check g.val := by
  intro ⟨g,h⟩
  show Check g
  cases g
  · exact checked0
  rename_i g
  cases g
  · exact checked1
  rename_i g
  cases g
  · exact checked2
  rename_i g
  cases g
  · exact checked3
  rename_i g
  cases g
  · exact checked4
  rename_i g
  cases g
  · exact checked5
  rename_i g
  cases g
  · exact checked6
  rename_i g
  cases g
  · exact checked7
  rename_i g
  cases g
  · exact checked8
  rename_i g
  cases g
  · exact checked9
  rename_i g
  cases g
  · exact checked10
  rename_i g
  omega

theorem witnessBits : (color 10).testBit 268410880 := by decide +kernel

theorem otherBits : (color 10).testBit 268390400 := by decide +kernel

end
end Pyramid
