import Five.E46.Code

namespace Five.E46
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

theorem valid30 : c.validPair 3 0 = true := by decide +kernel
theorem found30 : ∀ a, c.testMarker a 3 0 = true := by
  apply casesSix <;> decide +kernel

theorem valid31 : c.validPair 3 1 = true := by decide +kernel
theorem found31 : ∀ a, c.testMarker a 3 1 = true := by
  apply casesSix <;> decide +kernel

theorem valid32 : c.validPair 3 2 = true := by decide +kernel
theorem found32 : ∀ a, c.testMarker a 3 2 = true := by
  apply casesSix <;> decide +kernel

theorem valid34 : c.validPair 3 4 = true := by decide +kernel
theorem found34 : ∀ a, c.testMarker a 3 4 = true := by
  apply casesSix <;> decide +kernel

theorem valid35 : c.validPair 3 5 = true := by decide +kernel
theorem found35 : ∀ a, c.testMarker a 3 5 = true := by
  apply casesSix <;> decide +kernel

end Five.E46
