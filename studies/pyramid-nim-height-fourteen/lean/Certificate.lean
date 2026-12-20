import Class0
import Class1
import Class2
import Class3
import Class4
import Class5
import Class6
import Class7
import Class8
import Class9
import Class10

namespace Pyramid
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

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
