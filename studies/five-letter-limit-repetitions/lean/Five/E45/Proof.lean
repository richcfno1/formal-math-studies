import Five.E45.M0
import Five.E45.M1
import Five.E45.M2
import Five.E45.M3
import Five.E45.M4
import Five.E45.M5
import Five.E45.Pairs

namespace Five.E45
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked : Checked c where
  high := by decide
  size := sizes
  small := small
  proper := proper
  nodup := distinct
  occurs := present
  pair := by
    apply casesSix <;> apply casesSix <;> intro h
    · exact False.elim (h rfl)
    · exact valid01
    · exact valid02
    · exact valid03
    · exact valid04
    · exact valid05
    · exact valid10
    · exact False.elim (h rfl)
    · exact valid12
    · exact valid13
    · exact valid14
    · exact valid15
    · exact valid20
    · exact valid21
    · exact False.elim (h rfl)
    · exact valid23
    · exact valid24
    · exact valid25
    · exact valid30
    · exact valid31
    · exact valid32
    · exact False.elim (h rfl)
    · exact valid34
    · exact valid35
    · exact valid40
    · exact valid41
    · exact valid42
    · exact valid43
    · exact False.elim (h rfl)
    · exact valid45
    · exact valid50
    · exact valid51
    · exact valid52
    · exact valid53
    · exact valid54
    · exact False.elim (h rfl)
  safe := by
    apply casesSix <;> apply casesSix <;> intro h
    · exact False.elim (h rfl)
    · exact safe01
    · exact safe02
    · exact safe03
    · exact safe04
    · exact safe05
    · exact safe10
    · exact False.elim (h rfl)
    · exact safe12
    · exact safe13
    · exact safe14
    · exact safe15
    · exact safe20
    · exact safe21
    · exact False.elim (h rfl)
    · exact safe23
    · exact safe24
    · exact safe25
    · exact safe30
    · exact safe31
    · exact safe32
    · exact False.elim (h rfl)
    · exact safe34
    · exact safe35
    · exact safe40
    · exact safe41
    · exact safe42
    · exact safe43
    · exact False.elim (h rfl)
    · exact safe45
    · exact safe50
    · exact safe51
    · exact safe52
    · exact safe53
    · exact safe54
    · exact False.elim (h rfl)
  mark := by
    apply casesSix <;> apply casesSix <;> intro h
    · exact False.elim (h rfl)
    · exact found01
    · exact found02
    · exact found03
    · exact found04
    · exact found05
    · exact found10
    · exact False.elim (h rfl)
    · exact found12
    · exact found13
    · exact found14
    · exact found15
    · exact found20
    · exact found21
    · exact False.elim (h rfl)
    · exact found23
    · exact found24
    · exact found25
    · exact found30
    · exact found31
    · exact found32
    · exact False.elim (h rfl)
    · exact found34
    · exact found35
    · exact found40
    · exact found41
    · exact found42
    · exact found43
    · exact False.elim (h rfl)
    · exact found45
    · exact found50
    · exact found51
    · exact found52
    · exact found53
    · exact found54
    · exact False.elim (h rfl)

end Five.E45
