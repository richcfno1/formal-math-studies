import Intermediate.IGridMiniSeamSound
import Intermediate.IGridMiniCert50
import Intermediate.IGridMiniCert56
import Intermediate.IGridMiniCert62
import Intermediate.IGridMiniCert68
import Intermediate.IGridMiniCert74
import Intermediate.IGridMiniCert80
import Intermediate.IGridMiniCert86
import Intermediate.IGridMiniCert92
import Intermediate.IGridMiniCert98
import Intermediate.IGridMiniCert104
import Intermediate.IGridMiniCert110
import Intermediate.IGridMiniCert116
import Intermediate.IGridMiniCert122

namespace IGrid.SeamMini

theorem range {m A h B : Nat} (sh : Grid.Shape m A h) (hb : B=A*h) (ha : 50≤A)
    (hi : A<128) : ¬ Violation m A h B := by
  apply check_sound sh hb ha
  by_cases b50 : A<56
  · exact batch50 A (by omega) b50
  by_cases b56 : A<62
  · exact batch56 A (by omega) b56
  by_cases b62 : A<68
  · exact batch62 A (by omega) b62
  by_cases b68 : A<74
  · exact batch68 A (by omega) b68
  by_cases b74 : A<80
  · exact batch74 A (by omega) b74
  by_cases b80 : A<86
  · exact batch80 A (by omega) b80
  by_cases b86 : A<92
  · exact batch86 A (by omega) b86
  by_cases b92 : A<98
  · exact batch92 A (by omega) b92
  by_cases b98 : A<104
  · exact batch98 A (by omega) b98
  by_cases b104 : A<110
  · exact batch104 A (by omega) b104
  by_cases b110 : A<116
  · exact batch110 A (by omega) b110
  by_cases b116 : A<122
  · exact batch116 A (by omega) b116
  exact batch122 A (by omega) hi

end IGrid.SeamMini
